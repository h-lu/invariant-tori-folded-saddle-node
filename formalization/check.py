import json
import os
import re
import subprocess
import sys
from pathlib import Path


def run(*args, capture=False):
    result = subprocess.run(args, check=True, text=True, stdout=subprocess.PIPE if capture else None)
    if capture:
        return result.stdout


def verify_sources():
    manifest = json.loads(Path('lake-manifest.json').read_text())
    packages = Path(manifest['packagesDir'])
    for package in manifest['packages']:
        path = packages / package['name']
        assert re.fullmatch(r'https://github\.com/[\w.-]+/[\w.-]+', package['url'])
        assert re.fullmatch('[a-f0-9]{40}', package['rev'])
        assert run('git', '-C', path, 'rev-parse', 'HEAD', capture=True).strip() == package['rev']
        run('git', '-C', path, 'diff', '--quiet', 'HEAD', '--')
        if '--readonly' in sys.argv:
            assert not os.access(path, os.W_OK), path
            assert not os.access(path / '.lake', os.W_OK), path
    assert (packages / 'mathlib/lean-toolchain').read_text().strip() == Path('lean-toolchain').read_text().strip()
    assert run('git', 'hash-object', 'PaperLib/Dynamics/Flow/Fenichel/FiberContraction.lean', capture=True).strip() == 'fd8182ddb4cef93715fdf0d69a12d7414b07e38b'
    for path in Path('.').rglob('*.lean'):
        if path.parts[0] in ('.lake', '.work'):
            continue
        source = path.read_text()
        assert not path.is_symlink() and len(source.splitlines()) <= 10000, path
        assert re.match(r'\s*(?:/\-.*?\-/\s*)*module\s', source, re.S), path
        assert not re.search(r'\b(?:sorry|admit|axiom|sorryAx|native_decide|ofReduceBool)\b', source), path
    challenge = Path('Challenge.lean').read_text()
    assert len(challenge.splitlines()) <= 1000 and len(challenge.encode()) <= 102400
    assert all(name.startswith('Mathlib.') for name in re.findall(r'\bimport\s+(\S+)', challenge))


def audit():
    config = json.loads(Path('comparator.json').read_text())
    permitted = {'propext', 'Quot.sound', 'Classical.choice'}
    assert set(config['permitted_axioms']) == permitted
    report = run('lake', 'env', 'lean', 'Audit.lean', capture=True)
    print(report, end='')
    checked = set()
    for name, deps in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", report):
        assert set(deps.split(', ')) <= permitted, (name, deps)
        checked.add(name)
    checked.update(re.findall(r"'([^']+)' does not depend on any axioms", report))
    expected = set(re.findall(r'^#print axioms (\S+)', Path('Audit.lean').read_text(), re.M))
    assert set(config['theorem_names']) <= expected == checked


if __name__ == '__main__':
    os.chdir(Path(__file__).resolve().parent)
    os.environ.setdefault('LEAN_NUM_THREADS', '2')
    os.environ['GIT_OPTIONAL_LOCKS'] = '0'
    if not __debug__:
        raise RuntimeError('Assertions are required; do not run with -O')
    verify_sources()
    run('lake', 'build', 'Challenge')
    run('lake', 'build', 'Solution')
    audit()
