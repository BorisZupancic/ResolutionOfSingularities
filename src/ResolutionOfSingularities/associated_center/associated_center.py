r"""
Associated centers
==================

Compute the associated weighted center of an algebraic subscheme.  For a
non-affine subscheme the computation is performed chart by chart on affine
charts, and the local centers are collected into a charted
:class:`~ResolutionOfSingularities.weighted.weightings.WeightedSubscheme`.
"""

from .algorithms import Differential_Algorithm, Polyhedral_Algorithm
from ..weighted.weightings import WeightedSubscheme
from sage.schemes.affine.affine_subscheme import AlgebraicScheme_subscheme_affine
from sage.schemes.generic.algebraic_scheme import AlgebraicScheme_subscheme


def _normalise_charts(raw_charts):
    r"""
    Turn a chart decomposition into a dictionary of affine subschemes.
    """
    if isinstance(raw_charts, dict):
        charts = dict(raw_charts)
    else:
        raw_charts = tuple(raw_charts)
        if raw_charts and all(
            isinstance(item, tuple) and len(item) == 2 for item in raw_charts
        ):
            charts = dict(raw_charts)
        else:
            charts = {index: chart for index, chart in enumerate(raw_charts)}
    if not charts:
        raise NotImplementedError("the chart decomposition is empty")
    for key, chart in charts.items():
        if not isinstance(chart, AlgebraicScheme_subscheme_affine):
            raise NotImplementedError(
                f"chart {key!r} is not an affine subscheme"
            )
    return charts


def _affine_charts(Y):
    r"""
    Decompose a subscheme into affine charts.

    The following chart interfaces are supported:

    - an affine subscheme is already an affine chart;
    - a subscheme exposing an ``affine_charts()`` method;
    - a projective (or similarly covered) subscheme exposing ``affine_patch(i)``.
    """
    if isinstance(Y, AlgebraicScheme_subscheme_affine):
        return {None: Y}

    if hasattr(Y, "affine_charts") and callable(Y.affine_charts):
        return _normalise_charts(Y.affine_charts())

    if hasattr(Y, "affine_patch") and callable(Y.affine_patch):
        number_of_charts = None
        if hasattr(Y, "ambient_space"):
            ambient = Y.ambient_space()
            if hasattr(ambient, "dimension"):
                try:
                    number_of_charts = ambient.dimension() + 1
                except Exception:
                    number_of_charts = None

        charts = {}
        maximum = number_of_charts if number_of_charts is not None else 100
        for index in range(maximum):
            try:
                chart = Y.affine_patch(index)
            except (IndexError, ValueError, TypeError):
                if index == 0:
                    raise NotImplementedError(
                        "could not extract affine charts with affine_patch()"
                    )
                break
            if not isinstance(chart, AlgebraicScheme_subscheme_affine):
                raise NotImplementedError(
                    f"affine_patch({index}) did not produce an affine subscheme"
                )
            charts[index] = chart
        if charts:
            return charts

    raise NotImplementedError(
        "could not decompose the subscheme into affine charts; provide an "
        "affine_charts() method or work on affine patches"
    )


def _affine_associated_center(Y: AlgebraicScheme_subscheme_affine, method: str):
    r"""
    Compute the associated center on one affine chart; smooth charts use the
    empty center.
    """
    if method not in ("Differential", "Polyhedral"):
        raise ValueError(f"Unknown method '{method}'. Expected 'Differential' or 'Polyhedral'.")
    if Y.is_smooth():
        return WeightedSubscheme(Y.ambient_space(), [], [])
    if method == "Differential":
        return Differential_Algorithm(Y)
    return Polyhedral_Algorithm(Y)


def AssociatedCenter(Y: AlgebraicScheme_subscheme, method: str = "Differential") -> WeightedSubscheme:
    r"""
    Compute the associated center of an algebraic subscheme ``Y``.

    If ``Y`` is affine, the requested affine algorithm is used directly.
    For a non-affine subscheme, ``Y`` is decomposed into affine charts, the
    affine associated center is computed on every chart, and the local centers
    are returned as one charted
    :class:`~ResolutionOfSingularities.weighted.weightings.WeightedSubscheme`.

    INPUT:

    - ``Y`` -- an algebraic subscheme.
    - ``method`` -- ``'Differential'`` (default) or ``'Polyhedral'``.

    OUTPUT:

    - an affine :class:`~ResolutionOfSingularities.weighted.weightings.WeightedSubscheme`
      if ``Y`` is affine;
    - a charted :class:`~ResolutionOfSingularities.weighted.weightings.WeightedSubscheme`
      otherwise.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Y = X.subscheme(x^2 + y^3)
        sage: Z = AssociatedCenter(Y)
        sage: Z
        Weighted subscheme of Affine Space of dimension 2 over Rational Field defined by parameters [x, y] and invariant [2, 3]

    A projective curve::

        sage: P = ProjectiveSpace(QQ, 2, names=['x', 'y', 'z'])
        sage: x, y, z = P.coordinate_ring().gens()
        sage: Y = P.subscheme(x^2 + y*z)
        sage: Z = AssociatedCenter(Y)
        sage: Z.is_charted()
        True
        sage: Z.ncharts()
        3
        sage: sorted(Z.charts)
        [0, 1, 2]
    """
    if isinstance(Y, WeightedSubscheme) and Y.is_charted():
        charts = {
            key: AssociatedCenter(chart, method=method)
            for key, chart in Y.charts.items()
        }
        return WeightedSubscheme(Y.ambient_space(), charts=charts)

    if isinstance(Y, AlgebraicScheme_subscheme_affine):
        return _affine_associated_center(Y, method)

    charts = _affine_charts(Y)
    local_centers = {
        key: AssociatedCenter(chart, method=method)
        for key, chart in charts.items()
    }
    return WeightedSubscheme(Y.ambient_space(), charts=local_centers)


