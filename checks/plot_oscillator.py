"""Plot the two leading-coefficient errors in the coupled oscillator example.

The input must be the raw CSV produced by oscillator.py. No interpolation
or regression is used. Set MPLCONFIGDIR inside work/ for local runs.
"""

import argparse
import csv
import math
from pathlib import Path

import matplotlib as mpl
mpl.use("Agg")
from matplotlib import pyplot as plt
import numpy as np

SHIFT = -(1 + 1/(4*math.pi) + 1/(16*math.pi**2))
CUBIC = -0.25


def draw(data, output, gray=False):
    with data.open(encoding="utf-8") as source:
        rows = sorted(csv.DictReader(source), key=lambda x: float(x["eps"]))
    if len(rows) != 6:
        raise ValueError("Expected six returns")
    x = np.array([float(row["eps"]) for row in rows])
    shift = np.abs([float(row["mu_over_eps"]) - SHIFT for row in rows])
    cubic = np.abs([float(row["ell_x"]) - CUBIC for row in rows])
    if not np.allclose(x, 0.04/4.**np.arange(5, -1, -1), rtol=1.e-12, atol=0):
        raise ValueError("Incorrect eps grid")
    if not all(np.all(np.diff(y) > 0) for y in [x, shift, cubic]):
        raise ValueError("Unexpected ordering of measurements")
    c1, c2 = (".15", ".37") if gray else ("#1265A5", "#C55312")
    mpl.rcParams.update({
        "font.family": "serif", "mathtext.fontset": "cm",
        "font.size": 9.2, "axes.labelsize": 10, "axes.linewidth": 0.7,
        "pdf.fonttype": 42, "axes.spines.right": False, "axes.spines.top": False,
        "xtick.direction": "out", "ytick.direction": "out",
        "xtick.minor.visible": False, "ytick.minor.visible": False,
        "savefig.facecolor": "white",
    })
    fig, ax = plt.subplots(figsize=(4.65, 2.65), layout="constrained")
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(2.4e-5, .064)
    ax.set_ylim(2.3e-6, .12)
    ax.set_xticks([.0001, .001, .01])
    ax.set_yticks(10.**np.arange(-5,-0.9))
    ax.minorticks_off()
    ax.grid(which="major", linewidth=.5, color=".87")
    ax.set_axisbelow(True)
    ax.plot(x, shift, marker="s", markersize=5.0, linestyle="none",
            color=c1, label=r"$|\mu_*/\varepsilon-\mu_1|$")
    ax.plot(x, cubic, marker="o", markersize=5.4, linestyle="none",
            markerfacecolor="white", markeredgewidth=1.2, color=c2,
            label=r"$|\ell+1/4|$")
    ax.plot(x, x/10, linestyle=(0,(5,3)), linewidth=1.0,
            color=".32", label=r"$\varepsilon/10$")
    ax.set_xlabel(r"$\varepsilon$", labelpad=0)
    ax.set_ylabel("Absolute error")
    ax.legend(frameon=True, framealpha=1, edgecolor="none", facecolor="white",
              loc="upper left", borderpad=.25, fontsize=10,
              handlelength=1.7, handletextpad=.5, labelspacing=.4)
    metadata = {"CreationDate": None, "ModDate": None} if output.suffix == ".pdf" else {}
    fig.savefig(output, dpi=170, metadata=metadata)
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--gray", action="store_true")
    args = parser.parse_args()
    draw(args.input, args.output, args.gray)
