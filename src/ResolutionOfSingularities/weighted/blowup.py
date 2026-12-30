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

Construction of weighted blow-ups with centre a :class:`WeightedSubscheme`.

This module constructs the affine charts of a weighted blow-up of a single
affine ambient space, their pairwise transition maps, and the resulting glued
scheme.
"""

from __future__ import annotations

from sage.all import *
from sage.schemes.affine.affine_space import AffineSpace_generic
from sage.schemes.generic.scheme import Scheme
from sage.structure.sage_object import SageObject

from .weightings import WeightedSubscheme


def _primitive_weights(center: WeightedSubscheme) -> tuple[ZZ, ...]:
    r"""
    Return the primitive positive integer weights of ``center``.

    The weights of the weighted blow-up are proportional to ``center.w``.
    Scaling all weights by a common positive integer does not change the
    weighted blow-up, so we divide by their gcd.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: from ResolutionOfSingularities.weighted.blowup import _primitive_weights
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


class CyclicAction(SageObject):
    r"""
    A diagonal action of a finite cyclic group on a polynomial ring.

    INPUT:

    - ``order`` -- positive integer, the order of the cyclic group.
    - ``variable_weights`` -- sequence of integers giving the character
      weights of the variables modulo ``order``.

    EXAMPLES::

        sage: from ResolutionOfSingularities.weighted.blowup import CyclicAction
        sage: R.<t,u> = PolynomialRing(QQ)
        sage: action = CyclicAction(3, (1, -2))
        sage: action.order
        3
        sage: action.variable_weights
        (1, 1)
        sage: action.is_invariant(t^3)
        True
        sage: action.is_invariant(t*u)
        False
    """

    def __init__(self, order, variable_weights):
        self.order = ZZ(order)
        if self.order <= 0:
            raise ValueError("the order of a cyclic action must be positive")
        self._raw_variable_weights = tuple(ZZ(w) for w in variable_weights)
        self.variable_weights = tuple(
            w % self.order if self.order > 1 else ZZ(0)
            for w in self._raw_variable_weights
        )

    def _repr_(self):
        return (
            f"Cyclic action of order {self.order} with variable weights "
            f"{self.variable_weights}"
        )

    def is_trivial(self):
        """Return whether this is the trivial cyclic action."""
        return self.order == 1

    def exponent_weight(self, exponent):
        """Return the character weight of a monomial from its exponent tuple."""
        if self.order == 1:
            return ZZ(0)
        if len(exponent) != len(self.variable_weights):
            raise ValueError("the exponent tuple has the wrong length")
        return ZZ(
            sum(ZZ(e) * w for e, w in zip(exponent, self.variable_weights))
            % self.order
        )

    def is_invariant(self, element):
        """Return whether a polynomial, localization element, or ideal is invariant."""
        if self.order == 1:
            return True
        if hasattr(element, "gens") and not hasattr(element, "dict"):
            return all(self.is_invariant(g) for g in element.gens())
        if hasattr(element, "dict"):
            return all(
                self.exponent_weight(exponent) == 0
                for exponent, coefficient in element.dict().items()
                if coefficient != 0
            )
        try:
            numerator = element.numerator()
            denominator = element.denominator()
        except AttributeError as error:
            raise TypeError(
                f"cannot test invariance for element of type {type(element)}"
            ) from error
        return self.is_invariant(numerator) and self.is_invariant(denominator)


class WeightedBlowupChart(SageObject):
    r"""
    An affine chart of the weighted blow-up of an affine ambient space.

    Let :math:`Z_\bullet=(x_1^{a_1},\dots,x_k^{a_k})` be a weighted centre
    in the affine ambient space :math:`X` and let :math:`w` be the primitive
    integer weight vector.  The chart indexed by :math:`i` has the same number
    of coordinates as :math:`X`: an exceptional coordinate :math:`t`, ratio
    coordinates :math:`u_j` for :math:`j\neq i`, and the untouched remaining
    coordinates.  Its map to the ambient space is

    .. MATH::

        x_i = t^{w_i}, \qquad x_j = t^{w_j} u_j \quad (j\neq i).

    The chart carries the cyclic action of order :math:`w_i` that fixes the
    ambient coordinates.

    INPUT:

    - ``center`` -- a :class:`~ResolutionOfSingularities.weighted.weightings.WeightedSubscheme`
      on a single affine ambient space.
    - ``index`` -- integer, the index :math:`i` of the chart
      (``0 <= index < center.codim()``).

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: from ResolutionOfSingularities.weighted.blowup import WeightedBlowupChart
        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Z = WeightedSubscheme(X, [x, y], [2, 3])
        sage: U = WeightedBlowupChart(Z, 0)
        sage: U.index
        0
        sage: U.weights
        (3, 2)
        sage: U.coordinate_ring
        Multivariate Polynomial Ring in t, u1 over Rational Field
        sage: U.action
        Cyclic action of order 3 with variable weights (1, 1)
        sage: U.morphism.codomain() == X
        True
    """

    def __init__(self, center: WeightedSubscheme, index: int):
        if not isinstance(center, WeightedSubscheme):
            raise TypeError("center must be a WeightedSubscheme")
        ambient = center.ambient_space()
        if not isinstance(ambient, AffineSpace_generic):
            raise NotImplementedError(
                "weighted blow-up charts are only implemented for a single affine ambient space"
            )
        codim = center.codim()
        if codim == 0:
            if index != 0:
                raise IndexError("an empty weighted centre has a single chart with index 0")
        elif not (0 <= index < codim):
            raise IndexError(
                f"chart index {index} out of range for a centre of codimension {codim}"
            )

        self.center = center
        self.ambient = ambient
        self.index = index
        n = ambient.dimension()

        # An empty weighted centre (no parameters) gives the identity blow-up.
        if codim == 0:
            R = ambient.coordinate_ring()
            self.weights = ()
            self.parameters = [*R.gens()]
            self.extra_parameters = []
            self.action = CyclicAction(1, tuple(0 for _ in R.gens()))
            self._base_ring = ambient.base_ring()
            self._variable_names = tuple(R.variable_names())
            self._polynomial_ring = R
            self._relations = R.ideal(0)
            self.coordinate_ring = R
            self.scheme = Spec(R)
            self._ring_map = R.hom(list(R.gens()), R)
            self._ring_map_lift = self._ring_map
            self.ring_map = self._ring_map
            self.morphism = self.scheme.hom(self._ring_map, ambient)
            self._exceptional_ideal = R.ideal(0)
            self._exceptional_lift = self._exceptional_ideal
            return

        self.weights = _primitive_weights(center)
        k = len(self.weights)

        # Blowing up a Cartier divisor is the identity.  For a codimension-one
        # weighted centre (which is a principal Cartier divisor) there is a
        # single trivial chart.
        if k == 1:
            R = ambient.coordinate_ring()
            self.parameters = [*center.x]
            self.extra_parameters = []
            self.action = CyclicAction(1, tuple(0 for _ in R.gens()))
            self._base_ring = ambient.base_ring()
            self._variable_names = tuple(R.variable_names())
            self._polynomial_ring = R
            self._relations = R.ideal(0)
            self.coordinate_ring = R
            self.scheme = Spec(R)
            self._ring_map = R.hom(list(R.gens()), R)
            self._ring_map_lift = self._ring_map
            self.ring_map = self._ring_map
            self.morphism = self.scheme.hom(self._ring_map, ambient)
            self._exceptional_ideal = R.ideal(center.x)
            self._exceptional_lift = self._exceptional_ideal
            return

        self.parameters = list(center.complete_parameters())
        self.extra_parameters = self.parameters[k:]
        if len(self.parameters) != n:
            raise RuntimeError("could not complete the centre to a system of parameters")

        base_ring = ambient.base_ring()
        u_indices = [j for j in range(k) if j != index]
        extra_names = [f"y{a}" for a in range(n - k)]
        chart_names = ["t"] + [f"u{j}" for j in u_indices] + extra_names
        chart_ring = PolynomialRing(base_ring, chart_names)

        self._base_ring = base_ring
        self._variable_names = tuple(chart_names)
        self._u_indices = tuple(u_indices)
        self._t_variable = chart_ring.gen(0)
        self._u_variables = {
            j: chart_ring.gen(1 + position)
            for position, j in enumerate(u_indices)
        }
        action_order = self.weights[index]
        action_weights = (
            [1]
            + [-self.weights[j] for j in u_indices]
            + [0] * (n - k)
        )
        self.action = CyclicAction(action_order, action_weights)
        self._polynomial_ring = chart_ring
        self._relations = chart_ring.ideal(0)
        self.coordinate_ring = chart_ring
        self.scheme = Spec(chart_ring)

        # Map the parameter variables to this chart:
        # x_i = t^w_i and x_j = t^w_j * u_j for j != i.
        parameter_ring = PolynomialRing(
            base_ring, [f"X{a}" for a in range(n)]
        )
        t = self._t_variable
        parameter_images = []
        for j in range(k):
            if j == index:
                parameter_images.append(t ** self.weights[j])
            else:
                parameter_images.append(t ** self.weights[j] * self._u_variables[j])
        extra_start = 1 + len(u_indices)
        for a in range(n - k):
            parameter_images.append(chart_ring.gen(extra_start + a))

        parameter_map = parameter_ring.hom(parameter_images, chart_ring)

        # The completed parameters form a coordinate system on the ambient
        # affine space.  If they do not generate the ambient coordinate ring
        # we cannot pull the ambient structure sheaf back to this chart.
        parameter_to_ambient = parameter_ring.hom(self.parameters, ambient.coordinate_ring())
        try:
            ambient_to_parameter = parameter_to_ambient.inverse()
        except Exception as error:
            raise NotImplementedError(
                "the completed parameters of the weighted centre do not form a "
                "coordinate system on the ambient affine space"
            ) from error

        ambient_images = [
            parameter_map(ambient_to_parameter(g))
            for g in ambient.coordinate_ring().gens()
        ]
        self._ring_map = ambient.coordinate_ring().hom(ambient_images, chart_ring)
        self._ring_map_lift = self._ring_map
        self.ring_map = self._ring_map
        self.morphism = self.scheme.hom(self._ring_map, ambient)

        # The exceptional divisor is the zero locus of the exceptional
        # coordinate t.
        self._exceptional_ideal = chart_ring.ideal(t)
        self._exceptional_lift = self._exceptional_ideal

    def _repr_(self):
        r"""
        Return a string representation of the chart.

        EXAMPLES::

            sage: from ResolutionOfSingularities.weighted.weightings import *
            sage: from ResolutionOfSingularities.weighted.blowup import WeightedBlowupChart
            sage: X.<x,y> = AffineSpace(QQ, 2)
            sage: Z = WeightedSubscheme(X, [x, y], [2, 3])
            sage: WeightedBlowupChart(Z, 0)
            Weighted blow-up chart 0 of Weighted subscheme of Affine Space of dimension 2 over Rational Field defined by parameters [x, y] and invariant [2, 3]
        """
        return f"Weighted blow-up chart {self.index} of {self.center}"

    def pullback_ideal(self, I):
        r"""
        Return the total pullback of an ambient ideal or subscheme to this chart.

        EXAMPLES::

            sage: from ResolutionOfSingularities import *
            sage: from ResolutionOfSingularities.weighted.blowup import WeightedBlowupChart
            sage: X.<x,y> = AffineSpace(QQ, 2)
            sage: Y = X.subscheme(x^2 + y^3)
            sage: Z = WeightedSubscheme(X, [x, y], [2, 3])
            sage: U = WeightedBlowupChart(Z, 0)
            sage: U.pullback_ideal(Y).is_zero()
            False
        """
        if hasattr(I, "defining_ideal"):
            I = I.defining_ideal()
        return self.coordinate_ring.ideal([self._ring_map(g) for g in I.gens()])

    def affine_subscheme(self, I):
        r"""
        Return the affine subscheme defined by ``I`` in the chart coordinates,
        for affine smoothness and associated-center computations.
        """
        if hasattr(I, "defining_ideal"):
            I = I.defining_ideal()
        if not hasattr(self, "_affine_space"):
            self._affine_space = AffineSpace(
                len(self._variable_names),
                self._base_ring,
                names=list(self._variable_names),
            )
            ring = self._affine_space.coordinate_ring()
            self._affine_ring = ring
            self._to_affine_ring = self.coordinate_ring.hom(list(ring.gens()), ring)
        images = [self._to_affine_ring(g) for g in I.gens()]
        images = [g for g in images if not g.is_zero()]
        return self._affine_space.subscheme(images)

    def exceptional_ideal(self):
        r"""
        Return the ideal of the exceptional divisor in this chart.

        EXAMPLES::

            sage: from ResolutionOfSingularities import *
            sage: from ResolutionOfSingularities.weighted.blowup import WeightedBlowupChart
            sage: X.<x,y> = AffineSpace(QQ, 2)
            sage: Z = WeightedSubscheme(X, [x, y], [2, 3])
            sage: U = WeightedBlowupChart(Z, 0)
            sage: U.exceptional_ideal().is_zero()
            False
        """
        return self._exceptional_ideal

    def pullback_ideal_lift(self, I):
        r"""Return the total pullback ideal in the chart polynomial ring."""
        if hasattr(I, "defining_ideal"):
            I = I.defining_ideal()
        return self._polynomial_ring.ideal([self._ring_map_lift(g) for g in I.gens()])

    def strict_transform_ideal(self, I):
        r"""
        Return the strict transform ideal on this chart, obtained by saturating
        the total pullback by the exceptional ideal.

        EXAMPLES::

            sage: from ResolutionOfSingularities import *
            sage: X.<x,y> = AffineSpace(QQ, 2)
            sage: Y = X.subscheme(x^2 + y^2)
            sage: Z = WeightedSubscheme(X, [x, y], [1, 1])
            sage: U = WeightedBlowupChart(Z, 0)
            sage: J = U.strict_transform_ideal(Y)
            sage: J.is_one()
            False
        """
        total = self.pullback_ideal_lift(I) + self._relations
        if self._exceptional_lift.is_zero():
            strict_lift = total
        else:
            strict_lift = total.saturation(self._exceptional_lift)[0]
        images = [self.coordinate_ring(g) for g in strict_lift.gens()]
        images = [g for g in images if not g.is_zero()]
        result = self.coordinate_ring.ideal(images)
        try:
            result = self.coordinate_ring.ideal(result.groebner_basis())
        except Exception:
            pass
        return result

    def overlap_with(self, other: WeightedBlowupChart):
        r"""
        Return the gluing datum for the intersection of this chart with ``other``.

        EXAMPLES::

            sage: from ResolutionOfSingularities import *
            sage: X.<x,y> = AffineSpace(QQ, 2)
            sage: Z = WeightedSubscheme(X, [x, y], [1, 1])
            sage: charts = weighted_blowup_charts(Z)
            sage: U = charts[0].overlap_with(charts[1])
            sage: U.charts[0] is charts[0] and U.charts[1] is charts[1]
            True
        """
        return chart_overlap(self, other)


def weighted_blowup_charts(center: WeightedSubscheme):
    r"""
    Return the affine charts of the weighted blow-up along ``center``.

    For an affine weighted centre this returns a tuple of
    :class:`WeightedBlowupChart` objects.  For a charted weighted centre it
    returns a dictionary keyed by the ambient chart, whose values are the
    corresponding tuples of affine blow-up charts.

    INPUT:

    - ``center`` -- a :class:`~ResolutionOfSingularities.weighted.weightings.WeightedSubscheme`.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Z = WeightedSubscheme(X, [x,y], [2,3])
        sage: charts = weighted_blowup_charts(Z)
        sage: len(charts)
        2
        sage: [U.weights for U in charts]
        [(3, 2), (3, 2)]

    The ordinary blow-up is recovered when all weights are equal::

        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Z = WeightedSubscheme(X, [x,y], [1,1])
        sage: charts = weighted_blowup_charts(Z)
        sage: [U.coordinate_ring.ngens() for U in charts]
        [2, 2]
    """
    if isinstance(center, WeightedSubscheme) and center.is_charted():
        return {
            key: weighted_blowup_charts(local_center)
            for key, local_center in center.charts.items()
        }
    if center.codim() == 0:
        return (WeightedBlowupChart(center, 0),)
    return tuple(
        WeightedBlowupChart(center, index)
        for index in range(center.codim())
    )


class WeightedBlowupOverlap(SageObject):
    r"""
    Gluing datum for two affine weighted blow-up charts.

    For non-unit weights the overlap is a common finite root cover with
    transition coordinate :math:`q=t_j/t_i`, together with the lifted cyclic
    actions and maps to both charts.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Z = WeightedSubscheme(X, [x, y], [2, 3])
        sage: charts = weighted_blowup_charts(Z)
        sage: O = charts[0].overlap_with(charts[1])
        sage: O.morphism_to_chart(0).codomain() is charts[0].scheme
        True
        sage: O.chart_action(0).order, O.chart_action(1).order
        (3, 2)
        sage: R = X.coordinate_ring()
        sage: all(
        ....:     O.chart_action(0).is_invariant(O.ring_maps[0](charts[0].ring_map(g)))
        ....:     for g in R.gens())
        True
        sage: all(
        ....:     O.chart_action(1).is_invariant(O.ring_maps[1](charts[1].ring_map(g)))
        ....:     for g in R.gens())
        True
    """

    def __init__(self, chart_i, chart_j, scheme, ring_maps, morphisms, actions=None, localization_element=None):
        self.charts = (chart_i, chart_j)
        self.scheme = scheme
        self.coordinate_ring = scheme.coordinate_ring()
        self.ring_maps = ring_maps
        self.morphisms = morphisms
        self.actions = actions
        self._localization_element = localization_element

    def _repr_(self):
        return (
            f"Overlap of weighted blow-up charts {self.charts[0].index} "
            f"and {self.charts[1].index}"
        )

    def gluing_maps(self):
        r"""
        Return the two morphisms from the overlap cover to the two charts.

        EXAMPLES::

            sage: from ResolutionOfSingularities import *
            sage: X.<x,y> = AffineSpace(QQ, 2)
            sage: Z = WeightedSubscheme(X, [x, y], [1, 1])
            sage: charts = weighted_blowup_charts(Z)
            sage: O = charts[0].overlap_with(charts[1])
            sage: len(O.gluing_maps())
            2
        """
        return self.morphisms

    def morphism_to_chart(self, position: int):
        r"""
        Return the morphism from the overlap to either chart.

        ``position = 0`` gives the first chart and ``position = 1`` the second.
        """
        return self.morphisms[position]

    def chart_action(self, position: int):
        r"""
        Return the lift of the cyclic action of one of the charts to the
        overlap cover.
        """
        if self.actions is None:
            raise NotImplementedError("no actions were recorded for this overlap")
        return self.actions[position]

    def transition_ring_map(self, from_position: int, to_position: int):
        r"""
        Return the coordinate ring map describing the transition between the
        two charts.

        The returned map goes from the coordinate ring of the chart at
        ``from_position`` to the overlap coordinate ring.
        """
        return self.ring_maps[from_position]

    def pullback_ideal(self, position: int, I):
        r"""
        Pull back an ideal or subscheme from one of the two charts into the
        overlap coordinate ring.
        """
        if hasattr(I, "defining_ideal"):
            I = I.defining_ideal()
        ring_map = self.ring_maps[position]
        return self.coordinate_ring.ideal([ring_map(g) for g in I.gens()])

    def _clear_denominators_ideal(self, I):
        """Turn a localization ideal into the corresponding saturated
        polynomial-ring ideal."""
        L = self.coordinate_ring
        base = L.base_ring()
        generators = []
        for g in I.gens():
            if g == 0:
                continue
            if hasattr(g, "numerator"):
                generators.append(g.numerator())
            else:
                generators.append(base(g))
        J = base.ideal(generators)
        if self._localization_element is not None and not J.is_zero():
            J = J.saturation(self._localization_element)[0]
        return J

    def is_compatible(self, I0, I1):
        r"""Return whether two chart ideals define the same subscheme on the overlap."""
        J0 = self.pullback_ideal(0, I0)
        J1 = self.pullback_ideal(1, I1)
        if self._localization_element is None:
            return J0 == J1
        return self._clear_denominators_ideal(J0) == self._clear_denominators_ideal(J1)

    def swapped(self):
        r"""
        Return the same overlap with the roles of the two charts exchanged.
        """
        actions = None
        if self.actions is not None:
            actions = (self.actions[1], self.actions[0])
        return WeightedBlowupOverlap(
            self.charts[1],
            self.charts[0],
            self.scheme,
            (self.ring_maps[1], self.ring_maps[0]),
            (self.morphisms[1], self.morphisms[0]),
            actions=actions,
            localization_element=self._localization_element,
        )


def chart_overlap(chart_i: WeightedBlowupChart, chart_j: WeightedBlowupChart) -> WeightedBlowupOverlap:
    r"""
    Build the root-cover overlap of charts ``i`` and ``j``, including the
    transition maps and lifted cyclic actions.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Z = WeightedSubscheme(X, [x, y], [2, 3])
        sage: charts = weighted_blowup_charts(Z)
        sage: O = chart_overlap(charts[0], charts[1])
        sage: O.scheme.coordinate_ring().ngens()
        2
        sage: O.morphism_to_chart(0).domain() is O.scheme
        True
        sage: O.chart_action(0).order, O.chart_action(1).order
        (3, 2)
    """
    if not isinstance(chart_i, WeightedBlowupChart) or not isinstance(chart_j, WeightedBlowupChart):
        raise TypeError("both arguments must be WeightedBlowupChart objects")
    if chart_i is chart_j or chart_i.index == chart_j.index:
        raise ValueError("the two charts must be different")
    if chart_i.ambient != chart_j.ambient or chart_i.center.a != chart_j.center.a:
        raise ValueError("the two charts must belong to the same weighted blow-up")

    i, j = chart_i.index, chart_j.index
    weights = chart_i.weights
    k = len(weights)
    n = chart_i.coordinate_ring.ngens()
    extra_count = n - k
    base_ring = chart_i._base_ring

    # The common root cover has coordinates t, q^{+-1}, the u_l for l not in
    # {i,j}, and the untouched extra coordinates.
    remaining = [l for l in range(k) if l not in (i, j)]
    overlap_names = (
        ["t", "q"]
        + [f"u{l}" for l in remaining]
        + [f"y{a}" for a in range(extra_count)]
    )
    overlap_polynomial_ring = PolynomialRing(base_ring, overlap_names)
    t_var = overlap_polynomial_ring.gen(0)
    q_var = overlap_polynomial_ring.gen(1)
    overlap_ring = overlap_polynomial_ring.localization(q_var)
    overlap_scheme = Spec(overlap_ring)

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
    morphism_i = overlap_scheme.hom(ring_map_i, chart_i.scheme)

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
    morphism_j = overlap_scheme.hom(ring_map_j, chart_j.scheme)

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
    action_i = CyclicAction(weights[i], action_i_weights)
    action_j = CyclicAction(weights[j], action_j_weights)

    return WeightedBlowupOverlap(
        chart_i,
        chart_j,
        overlap_scheme,
        (ring_map_i, ring_map_j),
        (morphism_i, morphism_j),
        actions=(action_i, action_j),
        localization_element=q_var,
    )


class WeightedBlowupScheme(Scheme):
    r"""
    Weighted blow-up represented by smooth affine charts and equivariant
    overlaps.

    INPUT:

    - ``center_or_charts`` -- one of:

      * a :class:`~ResolutionOfSingularities.weighted.weightings.WeightedSubscheme`
        on an affine ambient space;
      * a charted :class:`~ResolutionOfSingularities.weighted.weightings.WeightedSubscheme`
        (for example the output of :func:`AssociatedCenter` on a non-affine
        subscheme);
      * an algebraic subscheme, in which case its associated center is computed
        first with :func:`AssociatedCenter`;
      * a sequence of :class:`WeightedBlowupChart` objects covering the same
        affine weighted centre.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Z = WeightedSubscheme(X, [x, y], [1, 1])
        sage: B = WeightedBlowupScheme(Z)
        sage: B.dimension()
        2
        sage: B.is_charted()
        False
        sage: len(B.charts)
        2
        sage: isinstance(B, Scheme)
        True
        sage: O = B.overlap(0, 1)
        sage: R = X.coordinate_ring()
        sage: all(
        ....:     O.ring_maps[0](B.chart(0).ring_map(g))
        ....:     == O.ring_maps[1](B.chart(1).ring_map(g))
        ....:     for g in R.gens())
        True

    For a non-affine subscheme the construction is carried out chart by chart::

        sage: P = ProjectiveSpace(QQ, 2, names=['x', 'y', 'z'])
        sage: x, y, z = P.coordinate_ring().gens()
        sage: Y = P.subscheme(x^2*z - y^3)
        sage: B = WeightedBlowupScheme(Y)
        sage: B.is_charted()
        True
        sage: B.ncharts()
        3
        sage: B.chart(2).is_charted()
        False
    """

    def __init__(self, center_or_charts):
        self._charted = False
        self.subscheme = None
        self._subscheme_charts = None

        if isinstance(center_or_charts, WeightedSubscheme):
            center = center_or_charts
        else:
            # Check whether this is a sequence of weighted blow-up charts.
            if isinstance(center_or_charts, (list, tuple)):
                candidate_charts = tuple(center_or_charts)
            else:
                candidate_charts = None

            if (
                candidate_charts is not None
                and candidate_charts
                and all(isinstance(c, WeightedBlowupChart) for c in candidate_charts)
            ):
                self.center = candidate_charts[0].center
                if any(c.center != self.center for c in candidate_charts):
                    raise ValueError("all charts must belong to the same weighted blow-up")
                self.charts = candidate_charts
                self._charts_by_index = {chart.index: chart for chart in self.charts}
                self._overlaps = None
                return

            # Otherwise treat the input as a subscheme and compute its center.
            from ..associated_center.associated_center import (
                AssociatedCenter,
                _affine_charts,
            )
            self.subscheme = center_or_charts
            center = AssociatedCenter(center_or_charts)
            try:
                self._subscheme_charts = _affine_charts(center_or_charts)
            except NotImplementedError:
                self._subscheme_charts = None

        if center.is_charted():
            self._charted = True
            self.center = center
            self.ambient = center.ambient_space()
            self.charts = {}
            for key, local_center in center.charts.items():
                local_blowup = WeightedBlowupScheme(local_center)
                if (
                    self._subscheme_charts is not None
                    and key in self._subscheme_charts
                ):
                    local_blowup.subscheme = self._subscheme_charts[key]
                self.charts[key] = local_blowup
            self._charts_by_index = {}
            self._overlaps = {}
            return

        self.center = center
        charts = weighted_blowup_charts(center)
        self.charts = tuple(charts)
        self._charts_by_index = {chart.index: chart for chart in self.charts}
        self._overlaps = None

    def is_charted(self):
        r"""Return whether this blow-up is stored over several ambient charts."""
        return self._charted

    def _repr_(self):
        if self._charted:
            return (
                f"Weighted blow-up scheme of {self.center} "
                f"described in ambient charts {tuple(self.charts)}"
            )
        return f"Weighted blow-up scheme with {len(self.charts)} chart(s) over {self.center.ambient_space()}"

    def ambient_space(self):
        r"""Return the original ambient scheme."""
        return self.center.ambient_space()

    def dimension(self):
        r"""
        Return the dimension of the weighted blow-up.

        EXAMPLES::

            sage: from ResolutionOfSingularities import *
            sage: X.<x,y> = AffineSpace(QQ, 2)
            sage: Z = WeightedSubscheme(X, [x, y], [2, 3])
            sage: WeightedBlowupScheme(Z).dimension()
            2
        """
        return self.center.ambient_space().dimension()

    def ncharts(self):
        r"""Return the number of charts in the construction."""
        return len(self.charts)

    def __getitem__(self, index):
        return self.chart(index)

    def chart(self, index):
        r"""
        Return a chart of the weighted blow-up.

        For an affine ambient space this is a :class:`WeightedBlowupChart`.
        For a charted blow-up it is the local :class:`WeightedBlowupScheme`
        over the corresponding ambient affine chart.
        """
        if self._charted:
            return self.charts[index]
        return self._charts_by_index[index]

    def chart_ambients(self):
        r"""Return the local affine ambient space of each chart."""
        if self._charted:
            return {
                key: local.center.ambient_space()
                for key, local in self.charts.items()
            }
        return {
            index: chart.ambient
            for index, chart in self._charts_by_index.items()
        }

    def smooth_charts(self):
        r"""
        Return all smooth affine charts, keyed by chart index or by
        ``(ambient_chart, local_chart)``.
        """
        if not self._charted:
            return {chart.index: chart for chart in self.charts}
        result = {}
        for outer_key, local_blowup in self.charts.items():
            for inner_key, chart in local_blowup.smooth_charts().items():
                result[(outer_key, inner_key)] = chart
        return result

    def smooth_chart(self, key):
        r"""Return the smooth chart object for the given key."""
        if not self._charted:
            return self._charts_by_index[key]
        outer_key, inner_key = key
        return self.charts[outer_key].smooth_chart(inner_key)

    def overlap(self, i: int, j: int) -> WeightedBlowupOverlap:
        r"""Return the overlap datum for charts ``i`` and ``j``, oriented as requested."""
        if self._charted:
            raise NotImplementedError(
                "cross-chart gluing of weighted blow-ups is not yet implemented"
            )
        if i == j:
            raise ValueError("an overlap requires two different charts")
        a, b = sorted((i, j))
        if self._overlaps is None:
            self._overlaps = {}
        if (a, b) not in self._overlaps:
            self._overlaps[(a, b)] = chart_overlap(
                self._charts_by_index[a], self._charts_by_index[b]
            )
        overlap = self._overlaps[(a, b)]
        if (i, j) == (a, b):
            return overlap
        return overlap.swapped()

    def transition_maps(self, i: int, j: int):
        r"""
        Return ``(U, f_i, f_j)``: the overlap cover and its morphisms to the
        two charts.

        EXAMPLES::

            sage: from ResolutionOfSingularities import *
            sage: X.<x,y> = AffineSpace(QQ, 2)
            sage: Z = WeightedSubscheme(X, [x, y], [1, 1])
            sage: B = WeightedBlowupScheme(Z)
            sage: U, f0, f1 = B.transition_maps(0, 1)
            sage: f0.codomain() is B.chart(0).scheme
            True
            sage: f1.codomain() is B.chart(1).scheme
            True
        """
        overlap = self.overlap(i, j)
        return overlap.scheme, overlap.morphisms[0], overlap.morphisms[1]

    def gluing_maps(self):
        r"""
        Return all pairwise gluing maps of the chart cover.

        EXAMPLES::

            sage: from ResolutionOfSingularities import *
            sage: X.<x,y> = AffineSpace(QQ, 2)
            sage: Z = WeightedSubscheme(X, [x, y], [1, 1])
            sage: WeightedBlowupScheme(Z).gluing_maps()
            {(0, 1): Overlap of weighted blow-up charts 0 and 1}
        """
        if self._charted:
            return {
                key: local.gluing_maps()
                for key, local in self.charts.items()
            }
        indices = sorted(self._charts_by_index)
        result = {}
        for a in range(len(indices)):
            for b in range(a + 1, len(indices)):
                i, j = indices[a], indices[b]
                result[(i, j)] = self.overlap(i, j)
        return result

    def _subscheme_chart_decomposition(self, Y=None):
        """Return a dictionary of affine chart subschemes for ``Y``."""
        if Y is None:
            Y = self.subscheme
        if Y is None:
            raise ValueError(
                "no subscheme was supplied; pass one explicitly or construct "
                "the blow-up from a subscheme"
            )
        if isinstance(Y, dict):
            return Y
        from ..associated_center.associated_center import _affine_charts
        return _affine_charts(Y)

    def pullback_ideals(self, Y=None):
        r"""
        Return the total pullback ideals of a subscheme on all charts.

        For an affine ambient space the output is a dictionary keyed by chart
        index.  For a charted ambient space it is a dictionary keyed by
        ambient chart, with nested dictionaries keyed by local chart index.

        EXAMPLES::

            sage: from ResolutionOfSingularities import *
            sage: X.<x,y> = AffineSpace(QQ, 2)
            sage: Y = X.subscheme(x^2 + y^2)
            sage: Z = WeightedSubscheme(X, [x, y], [1, 1])
            sage: B = WeightedBlowupScheme(Z)
            sage: sorted(B.pullback_ideals(Y))
            [0, 1]
        """
        if not self._charted:
            if Y is None:
                Y = self.subscheme
            if Y is None:
                raise ValueError(
                    "no subscheme was supplied; pass one explicitly or construct "
                    "the blow-up from a subscheme"
                )
            return {
                chart.index: chart.pullback_ideal(Y)
                for chart in self.charts
            }
        charts_Y = self._subscheme_chart_decomposition(Y)
        return {
            key: local.pullback_ideals(charts_Y[key])
            for key, local in self.charts.items()
        }

    def strict_transform_ideals(self, Y=None):
        r"""
        Return the strict transform ideals of a subscheme on all charts.

        Each chart ideal is obtained by saturating the total pullback by the
        exceptional ideal.

        EXAMPLES::

            sage: from ResolutionOfSingularities import *
            sage: X.<x,y> = AffineSpace(QQ, 2)
            sage: Y = X.subscheme(x^2 + y^2)
            sage: Z = WeightedSubscheme(X, [x, y], [1, 1])
            sage: B = WeightedBlowupScheme(Z)
            sage: J = B.strict_transform_ideals(Y)
            sage: sorted(J)
            [0, 1]
        """
        if not self._charted:
            if Y is None:
                Y = self.subscheme
            if Y is None:
                raise ValueError(
                    "no subscheme was supplied; pass one explicitly or construct "
                    "the blow-up from a subscheme"
                )
            return {
                chart.index: chart.strict_transform_ideal(Y)
                for chart in self.charts
            }
        charts_Y = self._subscheme_chart_decomposition(Y)
        return {
            key: local.strict_transform_ideals(charts_Y[key])
            for key, local in self.charts.items()
        }

    def strict_transform(self, Y=None):
        r"""
        Return the strict transform of ``Y`` as a :class:`ChartedSubscheme`
        on this weighted blow-up.

        EXAMPLES::

            sage: from ResolutionOfSingularities import *
            sage: X.<x,y> = AffineSpace(QQ, 2)
            sage: Y = X.subscheme(x^2 + y^3)
            sage: Z = AssociatedCenter(Y)
            sage: B = WeightedBlowupScheme(Z)
            sage: Y1 = B.strict_transform(Y)
            sage: Y1.ncharts()
            2
            sage: Y1.is_smooth()
            True
        """
        if Y is None:
            Y = self.subscheme
        if Y is None:
            raise ValueError(
                "no subscheme was supplied; pass one explicitly or construct "
                "the blow-up from a subscheme"
            )
        if not self._charted:
            ideals = {
                chart.index: chart.strict_transform_ideal(Y)
                for chart in self.charts
            }
            return ChartedSubscheme(self, ideals)

        charts_Y = self._subscheme_chart_decomposition(Y)
        ideals = {}
        for outer_key, local_blowup in self.charts.items():
            local_ideals = local_blowup.strict_transform_ideals(charts_Y[outer_key])
            for local_key, ideal in local_ideals.items():
                ideals[(outer_key, local_key)] = ideal
        return ChartedSubscheme(self, ideals)


class ChartedSubscheme(SageObject):
    r"""
    Closed subscheme on a charted weighted blow-up, given by chart-wise ideals.

    INPUT:

    - ``ambient`` -- a :class:`WeightedBlowupScheme` or other charted ambient.
    - ``ideals`` -- dictionary mapping chart keys to ideals in chart rings.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Y = X.subscheme(x^2 + y^3)
        sage: Z = AssociatedCenter(Y)
        sage: B = WeightedBlowupScheme(Z)
        sage: Y1 = B.strict_transform(Y)
        sage: Y1.ncharts()
        2
        sage: Y1.is_smooth()
        True
    """

    def __init__(self, ambient, ideals):
        if not isinstance(ideals, dict) or not ideals:
            raise TypeError("ideals must be a non-empty dictionary keyed by chart")
        self.ambient = ambient
        self._ideals = dict(ideals)
        self._affine_subschemes = {}

    def _repr_(self):
        return (
            f"Charted subscheme of {self.ambient} "
            f"described in {len(self._ideals)} chart(s)"
        )

    def is_charted(self):
        r"""Return ``True``; the subscheme is stored chart-wise."""
        return True

    def ambient_space(self):
        r"""Return the ambient weighted blow-up scheme."""
        return self.ambient

    def ncharts(self):
        r"""Return the number of charts."""
        return len(self._ideals)

    def ideal(self, key):
        r"""Return the defining ideal on chart ``key``."""
        return self._ideals[key]

    def __getitem__(self, key):
        return self.chart(key)

    def chart(self, key):
        r"""Return the affine subscheme on chart ``key``."""
        if key not in self._affine_subschemes:
            blowup_chart = self.ambient.smooth_chart(key)
            self._affine_subschemes[key] = blowup_chart.affine_subscheme(
                self._ideals[key]
            )
        return self._affine_subschemes[key]

    @property
    def charts(self):
        r"""Return a dictionary of chart-wise affine subschemes."""
        return {key: self.chart(key) for key in self._ideals}

    def affine_charts(self):
        r"""Return chart-wise affine subschemes for affine-only algorithms."""
        return self.charts

    def is_smooth(self):
        r"""
        Return whether every chart subscheme is smooth; empty and full charts
        are treated as smooth.
        """
        for key, ideal in self._ideals.items():
            if ideal.is_zero() or ideal.is_one():
                continue
            if not self.chart(key).is_smooth():
                return False
        return True

    def is_equivariant(self):
        r"""Return whether every local ideal is invariant under its chart action."""
        charts = self.ambient.smooth_charts()
        return all(
            charts[key].action.is_invariant(self._ideals[key])
            for key in self._ideals
        )

    def overlap_compatibility(self):
        r"""Return whether the chart ideals agree on all implemented overlaps."""
        charts = self.ambient.smooth_charts()
        if not self.ambient.is_charted():
            keys = sorted(charts)
            for a in range(len(keys)):
                for b in range(a + 1, len(keys)):
                    i, j = keys[a], keys[b]
                    overlap = self.ambient.overlap(i, j)
                    if not overlap.is_compatible(
                        self._ideals[i], self._ideals[j]
                    ):
                        return False
            return True

        for outer_key, local_ambient in self.ambient.charts.items():
            local_keys = [
                inner_key
                for (outer, inner_key) in self._ideals
                if outer == outer_key
            ]
            for a in range(len(local_keys)):
                for b in range(a + 1, len(local_keys)):
                    i, j = local_keys[a], local_keys[b]
                    overlap = local_ambient.overlap(i, j)
                    if not overlap.is_compatible(
                        self._ideals[(outer_key, i)],
                        self._ideals[(outer_key, j)],
                    ):
                        return False
        return True


def glue_weighted_blowup_charts(charts):
    r"""
    Glue a collection of weighted blow-up charts into a
    :class:`WeightedBlowupScheme`.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Z = WeightedSubscheme(X, [x, y], [2, 3])
        sage: B = glue_weighted_blowup_charts(weighted_blowup_charts(Z))
        sage: B.dimension()
        2
    """
    return WeightedBlowupScheme(tuple(charts))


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

    OUTPUT: a :class:`WeightedBlowupScheme`.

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
        return WeightedBlowupScheme(Y)
    if Y is None and center is not None:
        return WeightedBlowupScheme(center)
    if Y is None:
        raise TypeError("expected a subscheme or a weighted centre")
    if center is None:
        from ..associated_center.associated_center import AssociatedCenter
        center = AssociatedCenter(Y)
    return WeightedBlowupScheme(center)


def WeightedBlowup(Y=None, Z=None):
    r"""
    Alias for :func:`weighted_blowup` with the traditional module API.

    INPUT:

    - ``Y`` -- an algebraic subscheme, a :class:`WeightedSubscheme`, or ``None``.
    - ``Z`` -- optional :class:`WeightedSubscheme` centre.

    OUTPUT: a :class:`WeightedBlowupScheme`.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Y = X.subscheme(x^2 + y^3)
        sage: Z = AssociatedCenter(Y)
        sage: B = WeightedBlowup(Y, Z)
        sage: B.dimension()
        2
    """
    return weighted_blowup(Y, center=Z)
