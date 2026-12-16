"""
analysis/figures/style.py

Typography, colours and drawing helpers shared by the figures of the manuscript.
The figures are written as Encapsulated PostScript at their final size, for a text width
of 32 pc, with every label typeset by LaTeX in Times (newtx), as in the text.
PostScript has no transparency, so every tint is blended with white beforehand.

Author: Arash Hamzehloo, ETH Zurich, 2026
"""
import os
import shutil
import subprocess
from pathlib import Path

import matplotlib as mpl
mpl.use("agg")
from matplotlib import pyplot as plt
from matplotlib.cm import ScalarMappable
from matplotlib.colors import LinearSegmentedColormap, to_hex, to_rgb
from matplotlib.patches import FancyArrowPatch, Rectangle
from matplotlib.ticker import FixedLocator, LogLocator, NullFormatter
from matplotlib.transforms import ScaledTranslation
import numpy as np

HERE = Path(__file__).resolve().parent
OUT = Path(os.environ.get("FIGURE_DIR", HERE.parent.parent / "paper" / "figures"))
CACHE = Path(os.environ.get("FIGURE_CACHE", HERE / "cache"))
PREVIEW = os.environ.get("FIGURE_PREVIEW")          # a folder for PNG renderings of the EPS files
WIDTH = 384/72                                      # text width (32 pc), inches; included at 100 %

# Inks.  Black is the main ink; grey draws reference lines, leaders and secondary text, and
# the light tint fills regions that carry a meaning (bounds, excluded values).
INK, GREY, SOFT, TINT = "#000000", "#666666", "#8c8c8c", "#e6e6e6"

# Four hues, each with one role.  They were checked with the palette validator of the
# dataviz guidelines (OKLab lightness band, chroma floor, protan and deutan separation of
# every pair, normal-vision separation and contrast against white).
BLUE, VIOLET, GREEN, VERMILION = "#1d4f9c", "#8a5bc9", "#17895b", "#cf4a16"

# Roles.  Exponent functions keep their colour in every figure; for the Burgers flow, times
# before breaking are blue, the breaking time is black and later times are vermilion.
K41, SL, K62, BETA, BURGERS = INK, BLUE, VIOLET, GREEN, VERMILION
BEFORE, AT, AFTER = BLUE, INK, VERMILION
SMOOTH_CLASS, PRESHOCK_CLASS = BLUE, VIOLET

# One-hue ramps, light to dark (OKLCH lightness 0.77 to 0.35 at the hue of the base colour),
# for ordered families such as orders p or time differences.  The base colour is one step.
BLUES = ("#98b6e5", "#6d96d6", "#4172be", BLUE, "#103771")
VERMILIONS = ("#eaa28a", "#e07956", VERMILION, "#a3380c", "#7a2909")
VIOLETS = ("#bda9e0", "#a282d6", VIOLET, "#6a40a0", "#4e2e77")

# Line widths (points) and dash patterns.  Every line is at least 0.5 pt wide.
CURVE, MAIN, THIN, REF, HAIR = 1.0, 1.2, .7, .65, .5
DASHED, DOTTED, DASHDOT = (0, (3.6, 2.0)), (0, (1.0, 1.6)), (0, (5.0, 1.6, 1.0, 1.6))

# How each model is drawn; K62 is dash-dotted so that it stays apart from SL in greyscale.
STYLE = {
    "K41": dict(color=K41, lw=THIN, ls=DASHED, dash_capstyle="butt"),
    "SL": dict(color=SL, lw=MAIN, ls="-"),
    "K62": dict(color=K62, lw=CURVE, ls=DASHDOT, dash_capstyle="butt"),
    "beta": dict(color=BETA, lw=CURVE, ls="-"),
    "Burgers": dict(color=BURGERS, lw=CURVE, ls="-"),
}

mpl.rcParams.update({
    "text.usetex": True, "font.family": "serif",
    "font.serif": ["Computer Modern Roman"],        # matplotlib then adds no font package
    "text.latex.preamble": r"\usepackage[T1]{fontenc}\usepackage{newtxtext,newtxmath}",
    "font.size": 8, "text.color": INK, "axes.labelcolor": INK,
    "axes.labelsize": 9, "axes.linewidth": .6, "axes.edgecolor": INK,
    "axes.spines.top": True, "axes.spines.right": True, "axes.grid": False,
    "axes.facecolor": "white", "figure.facecolor": "white", "axes.axisbelow": False,
    "axes.labelpad": 3.0, "axes.unicode_minus": True,
    "xtick.direction": "in", "ytick.direction": "in", "xtick.top": True, "ytick.right": True,
    "xtick.color": INK, "ytick.color": INK, "xtick.labelsize": 8, "ytick.labelsize": 8,
    "xtick.major.size": 3.5, "ytick.major.size": 3.5,
    "xtick.minor.size": 2.0, "ytick.minor.size": 2.0,
    "xtick.major.width": .5, "ytick.major.width": .5,
    "xtick.minor.width": .5, "ytick.minor.width": .5,
    "xtick.major.pad": 3.5, "ytick.major.pad": 3.0,
    "xtick.minor.pad": 3.5, "ytick.minor.pad": 3.0,
    "legend.frameon": False, "legend.fontsize": 8, "legend.handlelength": 2.2,
    "legend.borderaxespad": .4, "legend.labelspacing": .3, "legend.handletextpad": .5,
    "lines.linewidth": CURVE, "lines.markersize": 3.6, "lines.markeredgewidth": .6,
    "lines.solid_capstyle": "butt", "lines.solid_joinstyle": "round",
    "lines.dash_capstyle": "butt", "lines.dash_joinstyle": "round",
    "patch.linewidth": .5, "hatch.linewidth": .5, "hatch.color": GREY,
    "path.simplify": False, "savefig.dpi": 1200, "ps.fonttype": 42, "ps.papersize": "letter",
})


def mix(colour, weight, other="#ffffff"):
    """Blend `colour` with `other` (white by default); weight 1 returns the colour itself."""
    a, b = np.array(to_rgb(colour)), np.array(to_rgb(other))
    return to_hex(np.clip(weight*a + (1 - weight)*b, 0, 1))


# Sequential maps use one hue from light to dark (equal steps of OKLCH lightness); the
# diverging map has two arms of equal lightness steps and a neutral grey midpoint.
SEQUENTIAL = LinearSegmentedColormap.from_list(
    "magnitude", ["#f4f7fc", "#d6e2f6", "#b2c9ec", "#8cacde", "#6890cf", "#4574bd", "#2758a5",
                  "#174284"])
DIVERGING = LinearSegmentedColormap.from_list(
    "signed", ["#4471b7", "#658dcc", "#8cacde", "#b7ccec", "#e0e9f6", "#efefef", "#f8e3dc",
               "#f2c1b1", "#ec9e85", "#e37a57", "#d2582c"])


def canvas(height, width=WIDTH):
    """A figure of the given size in inches.  The height is rounded to whole points: on the
    usetex route to EPS (LaTeX, dvips, Ghostscript) a fractional height shifts the drawing
    against the bounding box by up to a point."""
    return plt.figure(figsize=(width, round(height*72)/72), facecolor="white")


def finish(fig, name):
    """Write the figure as EPS (and, if FIGURE_PREVIEW is set, a PNG rendering of that EPS)."""
    OUT.mkdir(parents=True, exist_ok=True)
    path = OUT / (name + ".eps")
    fig.savefig(path, format="eps", metadata={"Creator": "analysis/figures", "Title": name})
    plt.close(fig)
    if PREVIEW:
        folder = Path(PREVIEW)
        folder.mkdir(parents=True, exist_ok=True)
        gs = shutil.which("gs")
        if gs:
            subprocess.run([gs, "-q", "-dSAFER", "-dBATCH", "-dNOPAUSE", "-dEPSCrop",
                            "-sDEVICE=png16m", "-r250", "-dTextAlphaBits=4",
                            "-dGraphicsAlphaBits=4", "-o", str(folder / (name + ".png")),
                            str(path)], check=True)
    return path


def axes(fig, box, xlabel="", ylabel=""):
    """Axes at box = (left, bottom, width, height) in inches from the lower-left corner."""
    width, height = fig.get_size_inches()
    ax = fig.add_axes([box[0]/width, box[1]/height, box[2]/width, box[3]/height])
    ax.set_xlabel(xlabel)
    ax.set_ylabel(ylabel)
    return ax


def sheet(fig, box=(0, 0, 1, 1), xlim=(0, 1), ylim=(0, 1)):
    """An invisible coordinate frame for schematics (box in figure fractions)."""
    ax = fig.add_axes(box)
    ax.axis("off")
    ax.set_xlim(*xlim)
    ax.set_ylim(*ylim)
    return ax


def shift(ax, dx, dy):
    """A transform that moves axes coordinates by (dx, dy) points."""
    return ax.transAxes + ScaledTranslation(dx/72, dy/72, ax.figure.dpi_scale_trans)


def tag(ax, letter, dx=-3.0, dy=5.0):
    """Panel label (a), (b), ... in upright type, just outside the top-left corner."""
    ax.text(0, 1, "(%s)" % letter, transform=shift(ax, dx, dy), ha="right", va="baseline",
            fontsize=9, color=INK)


def note(ax, x, y, s, size=8, ha="center", va="center", colour=INK, **kw):
    return ax.text(x, y, s, ha=ha, va=va, color=colour, fontsize=size, clip_on=False, **kw)


def arrow(ax, a, b, colour=INK, width=.6, scale=7.0, style="-|>", **kw):
    patch = FancyArrowPatch(a, b, color=colour, linewidth=width, shrinkA=0, shrinkB=0,
                            arrowstyle=style, mutation_scale=scale, clip_on=False, **kw)
    ax.add_patch(patch)
    return patch


def lead(ax, point, text_at, s, ha="left", va="center", size=8, colour=INK, gap=1.5):
    """A label joined to a point of a curve by a thin grey leader."""
    ax.annotate(s, point, xytext=text_at, ha=ha, va=va, fontsize=size, color=colour,
                annotation_clip=False, zorder=6,
                arrowprops=dict(arrowstyle="-", color=SOFT, lw=HAIR, shrinkA=gap, shrinkB=1.0))


def dot(ax, x, y, colour, solid=True, size=3.6, z=7, edge=None, marker="o"):
    ax.plot(x, y, marker, ms=size, mew=.6, mec=edge or colour, mfc=colour if solid else "white",
            zorder=z, clip_on=False, ls="none")


def guide(ax, x, y, colour=GREY, width=REF, z=1.8, dashes=DASHED):
    """A reference line: thin and dashed (or dotted), in grey or black."""
    ax.plot(x, y, color=colour, ls=dashes, lw=width, zorder=z, dash_capstyle="butt")


def model(ax, name, x, y, z=3, **kw):
    """A curve of exponents in the style of its model (see STYLE)."""
    style = dict(STYLE[name])
    style.update(kw)
    return ax.plot(x, y, zorder=z, **style)


def logticks(ax, axis="x", ticks=None, minor="auto"):
    """Logarithmic axis with labelled decades `ticks` and minor ticks: at 2,...,9 times each
    decade when the decades are wide enough, otherwise at the unlabelled decades."""
    target = ax.xaxis if axis == "x" else ax.yaxis
    if ticks is not None:
        target.set_major_locator(FixedLocator(ticks))
    lo, hi = (ax.get_xlim() if axis == "x" else ax.get_ylim())
    box = ax.get_position()
    length = (box.width*ax.figure.get_size_inches()[0] if axis == "x"
              else box.height*ax.figure.get_size_inches()[1])
    per_inch = np.log10(hi/lo)/length
    if minor == "auto":
        minor = "subs" if per_inch <= 3.2 else "decades"
    if minor == "subs":
        target.set_minor_locator(LogLocator(base=10, subs=np.arange(2, 10), numticks=999))
    else:
        target.set_minor_locator(LogLocator(base=10, subs=(1.0,), numticks=999))
    target.set_minor_formatter(NullFormatter())


def logaxes(ax, xlim=None, ylim=None, x=True, y=True):
    if x:
        ax.set_xscale("log")
    if y:
        ax.set_yscale("log")
    if xlim:
        ax.set_xlim(xlim)
    if ylim:
        ax.set_ylim(ylim)


def slope_mark(ax, x0, y0, power, label, decades=.8, size=8, side="right", colour=GREY):
    """A short guide of the given logarithmic slope, labelled at one end (log-log axes)."""
    x = np.array([x0, x0*10**decades])
    yv = y0*(x/x0)**power
    guide(ax, x, yv, colour=colour)
    if side == "right":
        ax.text(x[1]*1.25, yv[1], label, fontsize=size, ha="left", va="center", color=INK)
    else:
        ax.text(x[0]/1.25, yv[0], label, fontsize=size, ha="right", va="center", color=INK)


def box(ax, x, y, w, h, edge=SOFT, width=.5, z=0):
    """A plain rectangular outline for schematics, in the data coordinates of `ax`."""
    patch = Rectangle((x, y), w, h, fc="none", ec=edge, lw=width, zorder=z, clip_on=False)
    ax.add_patch(patch)
    return patch


def colourbar(fig, box_in, cmap, norm, ticks, labels=None, orientation="vertical", label=""):
    """A slim colour bar at box_in (inches) with ticks on its outer side."""
    width, height = fig.get_size_inches()
    cax = fig.add_axes([box_in[0]/width, box_in[1]/height, box_in[2]/width, box_in[3]/height])
    bar = fig.colorbar(ScalarMappable(norm, cmap), cax=cax, orientation=orientation,
                       ticks=ticks)
    bar.outline.set_linewidth(.5)
    bar.dividers.set_linewidth(.5)                  # unused, but no stroke below 0.5 pt
    bar.solids.set_edgecolor("face")
    bar.solids.set_linewidth(.5)
    cax.tick_params(which="both", direction="out", length=2.5, width=.5, pad=2.0,
                    labelsize=8, top=False, right=orientation == "vertical",
                    left=False, bottom=orientation == "horizontal")
    cax.minorticks_off()
    if labels is not None:
        (cax.set_yticklabels if orientation == "vertical" else cax.set_xticklabels)(labels)
    if label:
        (cax.set_ylabel if orientation == "vertical" else cax.set_xlabel)(label)
    return cax


def fractions(ax, ticks, labels, axis="x"):
    getattr(ax, "set_%sticks" % axis)(ticks)
    getattr(ax, "set_%sticklabels" % axis)(labels)


def cached(name, compute):
    """Reuse an array between runs; the folder is FIGURE_CACHE or analysis/figures/cache."""
    path = CACHE / (name + ".npy")
    if path.exists():
        return np.load(path)
    value = np.asarray(compute())
    CACHE.mkdir(parents=True, exist_ok=True)
    np.save(path, value)
    return value
