set -euo pipefail
cd "$(dirname "$0")/.."
test "$(git branch --show-current)" = lean-main-theorems-20261222
git diff --exit-code 987b4318114ffabc9d88e09bac8d8cf6528e9a8b -- paper checks figures records README.md SHA256SUMS toral-fsn-g3.pdf toral-fsn-author-source.zip
sha256sum -c SHA256SUMS
mkdir -p formalization/.work
archive="formalization/.work/${1:?checkpoint name}.tar.gz"
test ! -e "$archive"
tar --exclude=formalization/.lake --exclude=formalization/.work --exclude=__pycache__ --sort=name --owner=0 --group=0 --numeric-owner --mtime=@0 -czf "$archive" LICENSE FORMALIZATION-*.md formalization
sha256sum "$archive" | tee "$archive.sha256"
tar -tzf "$archive" | wc -l
