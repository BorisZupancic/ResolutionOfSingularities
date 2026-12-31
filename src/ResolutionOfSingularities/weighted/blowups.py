
# Copyright (C) 2026 Boris Zupancic <boris.zupancic@mail.mcgill.ca>
#
# This program is free software: you can redistribute it and/or modify
# it under the terms of the GNU General Public License as published by
# the Free Software Foundation, either version 3 of the License, or
# (at your option) any later version.
#
# This program is distributed in the hope that it will be useful,
# but WITHOUT ANY WARRANTY; without even the implied warranty of
# MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
# GNU General Public License for more details.
#
# You should have received a copy of the GNU General Public License
# along with this program.  If not, see <https://www.gnu.org/licenses/>.

r"""
Weighted blow-ups
=================

Weighted-specific constructions built on
:mod:`ResolutionOfSingularities.Orbifolds`.
"""

from __future__ import annotations

from sage.all import *
from sage.schemes.affine.affine_space import AffineSpace_generic
from sage.structure.sage_object import SageObject

from .weightings import WeightedSubscheme
from ..Orbifolds import (
    OrbifoldSubscheme,
    FiniteGroupAction,
    OrbifoldChart,
    OrbifoldTransitionMap,
    OrbifoldScheme,
    OrbifoldMorphism,
)


def _primitive_weights(center: WeightedSubscheme) -> tuple[ZZ, ...]:
    r"""
    Return the primitive positive integer weights of ``center``.

    The weights of the weighted blow-up are proportional to ``center.w``.
    Scaling all weights by a common positive integer does not change the
    weighted blow-up, so we divide by their gcd.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: from ResolutionOfSingularities.weighted.blowups import _primitive_weights
        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Z = WeightedSubscheme(X, [x, y], [2, 3])
        sage: _primitive_weights(Z)
        (3, 2)
    """
    if getattr(center, "is_charted", lambda: False)():
        raise NotImplementedError(
            "weighted blow-ups of charted weighted subschemes are not yet implemented"
        )
    if not center.a:
        raise ValueError("the weighted center must have at least one parameter")
    weights = tuple(ZZ(wi) for wi in center.w)
    if any(wi <= 0 for wi in weights):
        raise ValueError("the weights of a weighted blow-up must be positive")
    common = gcd(weights)
    return tuple(wi // common for wi in weights)



def _diagonal_action(group, ring, weights):
    r"""Return the diagonal action of a cyclic group with variable weights."""
    order = group.order()
    weights = tuple(weights)
    if len(weights) != ring.ngens():
        raise ValueError("the number of weights must match the ring variables")

    if order == 1:
        return FiniteGroupAction(group, ring, lambda g, element: element)

    def operation(g, element):
        exponent = (g(1) - 1) % order
        R = element.parent()
        if order == 2:
            images = [
                (-1 if (exponent * weight) % 2 else 1) * R.gen(i)
                for i, weight in enumerate(weights)
            ]
            return R.hom(images, R)(element)

        K = CyclotomicField(order)
        R_ext = PolynomialRing(K, names=R.variable_names())
        zeta = K.gen()
        images = [
            zeta ** ((exponent * weight) % order) * R_ext.gen(i)
            for i, weight in enumerate(weights)
        ]
        return R_ext.hom(images, R_ext)(element.change_ring(K))

    return FiniteGroupAction(group, ring, operation)


def _weighted_blowup_transition(
    chart_i: OrbifoldChart, chart_j: OrbifoldChart
) -> OrbifoldTransitionMap:
    r"""
    Build the root-cover overlap of two weighted blow-up charts, including
    the transition maps and lifted cyclic actions.
    """
    if not isinstance(chart_i, OrbifoldChart) or not isinstance(chart_j, OrbifoldChart):
        raise TypeError("both arguments must be OrbifoldChart objects")
    if chart_i is chart_j or chart_i.index == chart_j.index:
        raise ValueError("the two charts must be different")
    if chart_i.ambient != chart_j.ambient or chart_i.weights != chart_j.weights:
        raise ValueError("the two charts must belong to the same weighted blow-up")

    i, j = chart_i.index, chart_j.index
    weights = chart_i.weights
    k = len(weights)
    n = chart_i.coordinate_ring.ngens()
    extra_count = n - k
    base_ring = chart_i.coordinate_ring.base_ring()

    # The common root cover has coordinates t, q^{+-1}, the u_l for l not in
    # {i,j}, and the untouched extra coordinates.
    remaining = [l for l in range(k) if l not in (i, j)]
    overlap_names = (
        ["t", "q"]
        + [f"u{l}" for l in remaining]
        + [f"y{a}" for a in range(extra_count)]
    )
    overlap_polynomial_ring = PolynomialRing(base_ring, overlap_names)
    q_var = overlap_polynomial_ring.gen(1)
    overlap_ring = overlap_polynomial_ring.localization(q_var)

    w_u_vars = {
        l: overlap_ring.gen(2 + position)
        for position, l in enumerate(remaining)
    }

    # Map chart i into the root cover:
    # t_i -> t, u_{i,j} -> q^{w_j}, u_{i,l} -> u_l.
    images_i = [overlap_ring.gen(0)]
    for l in chart_i._u_indices:
        if l == j:
            images_i.append(q_var ** weights[j])
        else:
            images_i.append(w_u_vars[l])
    for a in range(extra_count):
        images_i.append(overlap_ring.gen(k + a))

    if len(images_i) != n:
        raise RuntimeError("could not match the coordinates of chart i")

    ring_map_i = chart_i.coordinate_ring.hom(images_i, overlap_ring)

    # Map chart j into the root cover:
    # t_j -> t*q, u_{j,i} -> q^{-w_i}, u_{j,l} -> u_l*q^{-w_l}.
    images_j = [overlap_ring.gen(0) * q_var]
    for l in chart_j._u_indices:
        if l == i:
            images_j.append(q_var ** (-weights[i]))
        else:
            images_j.append(w_u_vars[l] * q_var ** (-weights[l]))
    for a in range(extra_count):
        images_j.append(overlap_ring.gen(k + a))

    if len(images_j) != n:
        raise RuntimeError("could not match the coordinates of chart j")

    ring_map_j = chart_j.coordinate_ring.hom(images_j, overlap_ring)

    # Lift both cyclic actions to the root cover.
    # On chart i: t -> zeta t, u_{i,j} -> zeta^{-w_j} u_{i,j}.
    action_i_weights = (
        [1, -1]
        + [-weights[l] for l in remaining]
        + [0] * extra_count
    )
    # On chart j: t_j -> eta t_j, u_{j,l} -> eta^{-w_l} u_{j,l}.
    action_j_weights = (
        [0, 1]
        + [0] * len(remaining)
        + [0] * extra_count
    )
    group_i = CyclicPermutationGroup(weights[i])
    action_i = _diagonal_action(group_i, overlap_ring, action_i_weights)
    group_j = CyclicPermutationGroup(weights[j])
    action_j = _diagonal_action(group_j, overlap_ring, action_j_weights)

    return chart_i.transition_map(
        chart_j,
        (ring_map_i, ring_map_j),
        actions=(action_i, action_j),
        localization_element=q_var,
    )

def weighted_blowup_chart(center: WeightedSubscheme, index: int, scheme=None):
    r"""
    Add an affine orbifold chart of a weighted blow-up to ``scheme``.

    If ``scheme`` is omitted, a new :class:`OrbifoldScheme` of the ambient
    dimension and base ring is created.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Z = WeightedSubscheme(X, [x, y], [2, 3])
        sage: B = OrbifoldScheme(2, QQ)
        sage: U = weighted_blowup_chart(Z, 0, scheme=B)
        sage: U.index
        0
        sage: U.weights
        (3, 2)
        sage: U.coordinate_ring
        Multivariate Polynomial Ring in t, u1 over Rational Field
        sage: U.action
        Cyclic group of order 3 as a permutation group acting on Multivariate Polynomial Ring in t, u1 over Rational Field
        sage: U.morphism.codomain() == X
        True
    """
    if not isinstance(center, WeightedSubscheme):
        raise TypeError("center must be a WeightedSubscheme")
    ambient = center.ambient_space()
    if isinstance(ambient, OrbifoldScheme):
        ambient_ring = center.coordinate_ring
        if getattr(center, "_local_chart", None) is not None:
            ambient_target = center._local_chart.scheme
        else:
            ambient_target = ambient
    elif isinstance(ambient, AffineSpace_generic):
        ambient_ring = ambient.coordinate_ring()
        ambient_target = ambient
    else:
        raise NotImplementedError(
            "weighted blow-up charts are only implemented for a single affine ambient space"
        )
    if scheme is None:
        scheme = OrbifoldScheme(ambient.dimension(), ambient.base_ring())
        scheme.ambient = ambient
    if not isinstance(scheme, OrbifoldScheme):
        raise TypeError("scheme must be an OrbifoldScheme")

    codim = center.codim()
    if codim == 0:
        if index != 0:
            raise IndexError("an empty weighted centre has a single chart with index 0")
    elif not (0 <= index < codim):
        raise IndexError(
            f"chart index {index} out of range for a centre of codimension {codim}"
        )
    n = ambient.dimension()

    def _finish(chart, weights, parameters, extra_parameters):
        chart.center = center
        chart.ambient = ambient
        chart.weights = weights
        chart.parameters = parameters
        chart.extra_parameters = extra_parameters
        return chart

    # An empty weighted centre (no parameters) gives the identity blow-up.
    if codim == 0:
        names = list(ambient_ring.variable_names())
        action_group = CyclicPermutationGroup(1)
        action = _diagonal_action(
            action_group, ambient_ring, tuple(0 for _ in ambient_ring.gens())
        )
        chart = scheme.chart(names, action=action, key=index)
        chart_ring = chart.coordinate_ring
        chart = _finish(
            chart, (), [*ambient_ring.gens()], []
        )
        chart._polynomial_ring = chart_ring
        chart._relations = chart_ring.ideal(0)
        ring_map = ambient_ring.hom(list(chart_ring.gens()), chart_ring)
        chart._ring_map = ring_map
        chart._ring_map_lift = ring_map
        chart.ring_map = ring_map
        chart.morphism = chart.scheme.hom(ring_map, ambient_target)
        chart._exceptional_ideal = chart_ring.ideal(0)
        chart._exceptional_lift = chart._exceptional_ideal
        return chart

    weights = _primitive_weights(center)
    k = len(weights)

    # Blowing up a Cartier divisor is the identity.  For a codimension-one
    # weighted centre (which is a principal Cartier divisor) there is a
    # single trivial chart.
    if k == 1:
        names = list(ambient_ring.variable_names())
        action_group = CyclicPermutationGroup(1)
        action = _diagonal_action(
            action_group, ambient_ring, tuple(0 for _ in ambient_ring.gens())
        )
        chart = scheme.chart(names, action=action, key=index)
        chart_ring = chart.coordinate_ring
        chart = _finish(chart, weights, [*center.x], [])
        chart._polynomial_ring = chart_ring
        chart._relations = chart_ring.ideal(0)
        ring_map = ambient_ring.hom(list(chart_ring.gens()), chart_ring)
        chart._ring_map = ring_map
        chart._ring_map_lift = ring_map
        chart.ring_map = ring_map
        chart.morphism = chart.scheme.hom(ring_map, ambient_target)
        # For a codimension-one centre, the exceptional Cartier divisor is
        # generated by the images of the centre parameters.
        chart._exceptional_ideal = chart_ring.ideal(
            [ring_map(g) for g in center.x]
        )
        chart._exceptional_lift = chart._exceptional_ideal
        return chart

    parameters = list(center.complete_parameters())
    extra_parameters = parameters[k:]
    if len(parameters) != n:
        raise RuntimeError("could not complete the centre to a system of parameters")

    base_ring = ambient.base_ring()
    u_indices = [j for j in range(k) if j != index]
    extra_names = [f"y{a}" for a in range(n - k)]
    chart_names = ["t"] + [f"u{j}" for j in u_indices] + extra_names
    chart_ring = PolynomialRing(base_ring, chart_names)
    action_order = weights[index]
    action_weights = (
        [1]
        + [-weights[j] for j in u_indices]
        + [0] * (n - k)
    )
    action_group = CyclicPermutationGroup(action_order)
    action = _diagonal_action(action_group, chart_ring, action_weights)
    chart = scheme.chart(chart_names, action=action, key=index)
    chart_ring = chart.coordinate_ring
    chart = _finish(chart, weights, parameters, extra_parameters)

    chart._u_indices = tuple(u_indices)
    chart._t_variable = chart_ring.gen(0)
    chart._u_variables = {
        j: chart_ring.gen(1 + position)
        for position, j in enumerate(u_indices)
    }
    chart._polynomial_ring = chart_ring
    chart._relations = chart_ring.ideal(0)

    # Map the parameter variables to this chart:
    # x_i = t^w_i and x_j = t^w_j * u_j for j != i.
    parameter_ring = PolynomialRing(
        base_ring, [f"X{a}" for a in range(n)]
    )
    t = chart._t_variable
    parameter_images = []
    for j in range(k):
        if j == index:
            parameter_images.append(t ** chart.weights[j])
        else:
            parameter_images.append(t ** chart.weights[j] * chart._u_variables[j])
    extra_start = 1 + len(u_indices)
    for a in range(n - k):
        parameter_images.append(chart_ring.gen(extra_start + a))

    parameter_map = parameter_ring.hom(parameter_images, chart_ring)

    # The completed parameters form a coordinate system on the ambient
    # affine space.  If they do not generate the ambient coordinate ring
    # we cannot pull the ambient structure sheaf back to this chart.
    parameter_to_ambient = parameter_ring.hom(chart.parameters, ambient_ring)
    try:
        ambient_to_parameter = parameter_to_ambient.inverse()
    except Exception as error:
        raise NotImplementedError(
            "the completed parameters of the weighted centre do not form a "
            "coordinate system on the ambient affine space"
        ) from error

    ambient_images = [
        parameter_map(ambient_to_parameter(g))
        for g in ambient_ring.gens()
    ]
    chart._ring_map = ambient_ring.hom(ambient_images, chart_ring)
    chart._ring_map_lift = chart._ring_map
    chart.ring_map = chart._ring_map
    chart.morphism = chart.scheme.hom(chart._ring_map, ambient_target)

    # The exceptional divisor is the zero locus of the exceptional
    # coordinate t.
    chart._exceptional_ideal = chart_ring.ideal(t)
    chart._exceptional_lift = chart._exceptional_ideal
    return chart


def _register_weighted_transitions(charts):
    for a in range(len(charts)):
        for b in range(a + 1, len(charts)):
            _weighted_blowup_transition(charts[a], charts[b])


def weighted_blowup_charts(center: WeightedSubscheme, scheme=None):
    r"""
    Return the affine charts of the weighted blow-up along ``center``.

    For an affine weighted centre this returns a tuple of
    :class:`OrbifoldChart` objects.  For a charted weighted centre it
    returns a dictionary keyed by the ambient chart, whose values are the
    corresponding tuples of affine blow-up charts.

    INPUT:

    - ``center`` -- a :class:`~ResolutionOfSingularities.weighted.weightings.WeightedSubscheme`.
    - ``scheme`` -- optional :class:`OrbifoldScheme` in which to create the charts.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Z = WeightedSubscheme(X, [x,y], [2,3])
        sage: B = OrbifoldScheme(2, QQ)
        sage: charts = weighted_blowup_charts(Z, scheme=B)
        sage: len(charts)
        2
        sage: [U.weights for U in charts]
        [(3, 2), (3, 2)]

    The ordinary blow-up is recovered when all weights are equal::

        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Z = WeightedSubscheme(X, [x,y], [1,1])
        sage: B = OrbifoldScheme(2, QQ)
        sage: charts = weighted_blowup_charts(Z, scheme=B)
        sage: [U.coordinate_ring.ngens() for U in charts]
        [2, 2]
    """
    if isinstance(center, WeightedSubscheme) and center.is_charted():
        return {
            key: weighted_blowup_charts(local_center)
            for key, local_center in center.charts.items()
        }
    if scheme is None:
        ambient = center.ambient_space()
        scheme = OrbifoldScheme(ambient.dimension(), ambient.base_ring())
        scheme.ambient = ambient
    if center.codim() == 0:
        charts = [weighted_blowup_chart(center, 0, scheme=scheme)]
    else:
        charts = [
            weighted_blowup_chart(center, index, scheme=scheme)
            for index in range(center.codim())
        ]
    _register_weighted_transitions(charts)
    return tuple(charts)


def weighted_blowup_scheme(center_or_charts):
    r"""
    Build an orbifold scheme for a weighted blow-up from a centre, charts, or
    a subscheme.
    """
    subscheme = None

    if isinstance(center_or_charts, WeightedSubscheme):
        center = center_or_charts
    else:
        if isinstance(center_or_charts, (list, tuple)):
            candidate_charts = tuple(center_or_charts)
        else:
            candidate_charts = None

        if (
            candidate_charts is not None
            and candidate_charts
            and all(isinstance(c, OrbifoldChart) for c in candidate_charts)
        ):
            scheme = candidate_charts[0]._orbifold
            if any(c._orbifold is not scheme for c in candidate_charts):
                raise ValueError("all charts must belong to the same orbifold scheme")
            return scheme

        from ..associated_center.associated_center import AssociatedCenter
        subscheme = center_or_charts
        center = AssociatedCenter(center_or_charts)

    ambient = center.ambient_space()
    if center.is_charted():
        scheme = OrbifoldScheme(ambient.dimension(), ambient.base_ring())
        scheme.ambient = ambient
        for key, local_center in center.charts.items():
            local_blowup = weighted_blowup_scheme(local_center)
            scheme.add_local_scheme(key, local_blowup)
        scheme.center = center
        scheme.subscheme = subscheme
        return scheme

    scheme = OrbifoldScheme(ambient.dimension(), ambient.base_ring())
    scheme.ambient = ambient
    weighted_blowup_charts(center, scheme=scheme)
    scheme.center = center
    scheme.subscheme = subscheme
    return scheme


def glue_weighted_blowup_charts(charts):
    r"""
    Return the orbifold scheme containing the given weighted blow-up charts.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Z = WeightedSubscheme(X, [x, y], [2, 3])
        sage: B = glue_weighted_blowup_charts(weighted_blowup_charts(Z))
        sage: B.dimension()
        2
    """
    return weighted_blowup_scheme(tuple(charts))


def _chart_pullback_ideal_lift(chart, I):
    if hasattr(I, "defining_ideal"):
        I = I.defining_ideal()
    return chart._polynomial_ring.ideal(
        [chart._ring_map_lift(g) for g in I.gens()]
    )


def _chart_strict_transform_ideal(chart, I):
    total = _chart_pullback_ideal_lift(chart, I) + chart._relations
    if chart._exceptional_lift.is_zero():
        strict_lift = total
    else:
        strict_lift = total.saturation(chart._exceptional_lift)[0]
    images = [chart.coordinate_ring(g) for g in strict_lift.gens()]
    images = [g for g in images if not g.is_zero()]
    result = chart.coordinate_ring.ideal(images)
    try:
        result = chart.coordinate_ring.ideal(result.groebner_basis())
    except Exception:
        pass
    return result


def pullback_ideals(B, Y):
    r"""
    Return the total pullback ideals of ``Y`` on all charts of the weighted
    blow-up ``B``.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Y = X.subscheme(x^2 + y^3)
        sage: B = weighted_blowup(Y)
        sage: sorted(pullback_ideals(B, Y))
        [0, 1]
    """
    if not B.is_charted():
        return {
            chart.index: chart.coordinate_ring.ideal(
                [chart.ring_map(g) for g in Y.defining_ideal().gens()]
            )
            if hasattr(Y, "defining_ideal")
            else chart.coordinate_ring.ideal(
                [chart.ring_map(g) for g in Y.gens()]
            )
            for chart in B.charts
        }
    from ..associated_center.associated_center import _affine_charts
    charts_Y = Y if isinstance(Y, dict) else _affine_charts(Y)
    return {
        key: pullback_ideals(local, charts_Y[key])
        for key, local in B.charts.items()
    }


def _strict_transform_ideals(B, Y):
    if not B.is_charted():
        return {
            chart.index: _chart_strict_transform_ideal(chart, Y)
            for chart in B.charts
        }
    from ..associated_center.associated_center import _affine_charts
    charts_Y = Y if isinstance(Y, dict) else _affine_charts(Y)
    return {
        key: _strict_transform_ideals(local, charts_Y[key])
        for key, local in B.charts.items()
    }


def _flatten_ideal_dict(ideals, prefix=()):
    result = {}
    for key, value in ideals.items():
        if isinstance(value, dict):
            result.update(_flatten_ideal_dict(value, prefix + (key,)))
        else:
            result[prefix + (key,)] = value
    return result


def strict_transform(B, Y):
    r"""
    Return the strict transform of ``Y`` on the weighted blow-up ``B``.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Y = X.subscheme(x^2 + y^3)
        sage: B = weighted_blowup(Y)
        sage: W = strict_transform(B, Y)
        sage: W.is_smooth()
        True
    """
    ideals = _strict_transform_ideals(B, Y)
    if B.is_charted():
        ideals = _flatten_ideal_dict(ideals)
    return OrbifoldSubscheme(B, ideals)



def weighted_blowup(Y=None, center=None):
    r"""
    Compute the weighted blow-up of a subscheme or weighted centre.

    If ``center`` is omitted, the associated centre of ``Y`` is computed first
    with :func:`AssociatedCenter`.  For non-affine subschemes the computation
    is carried out chart by chart on affine charts of the ambient space.

    INPUT:

    - ``Y`` -- an algebraic subscheme, or a :class:`WeightedSubscheme`.
    - ``center`` -- optional :class:`WeightedSubscheme`; if omitted, computed
      with :func:`AssociatedCenter`.

    OUTPUT: a :class:`OrbifoldScheme`.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Y = X.subscheme(x^2 + y^3)
        sage: B = weighted_blowup(Y)
        sage: B.dimension()
        2

    For a projective subscheme::

        sage: P = ProjectiveSpace(QQ, 2, names=['x', 'y', 'z'])
        sage: x, y, z = P.coordinate_ring().gens()
        sage: Y = P.subscheme(x^2*z - y^3)
        sage: B = weighted_blowup(Y)
        sage: B.is_charted()
        True
        sage: B.ncharts()
        3
    """
    if isinstance(Y, WeightedSubscheme) and center is None:
        return weighted_blowup_scheme(Y)
    if Y is None and center is not None:
        return weighted_blowup_scheme(center)
    if Y is None:
        raise TypeError("expected a subscheme or a weighted centre")
    if center is None:
        from ..associated_center.associated_center import AssociatedCenter
        center = AssociatedCenter(Y)
    return weighted_blowup_scheme(center)




def WeightedBlowup(Y=None, Z=None):
    r"""
    Construct the weighted blow-up of ``Y`` along ``Z``.

    INPUT:

    - ``Y`` -- an algebraic subscheme, a :class:`WeightedSubscheme`, or ``None``.
    - ``Z`` -- optional :class:`WeightedSubscheme` centre.

    OUTPUT:

    A pair ``(B, phi)`` where ``B`` is the blown-up :class:`OrbifoldScheme`
    and ``phi`` is the :class:`OrbifoldMorphism` from ``B`` onto the original
    ambient space.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Y = X.subscheme(x^2 + y^3)
        sage: Z = AssociatedCenter(Y)
        sage: B, phi = WeightedBlowup(Y, Z)
        sage: B.dimension()
        2
        sage: phi.domain() is B
        True
        sage: phi.codomain() == X
        True
    """
    B = weighted_blowup(Y, center=Z)
    codomain = getattr(B, "ambient", None)
    phi = OrbifoldMorphism(
        B,
        codomain,
        proper=True,
        surjective=True,
        isomorphism_outside_singular_locus=True,
    )
    return B, phi

