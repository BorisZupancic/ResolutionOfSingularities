
from .Algorithms import Differential_Algorithm, Polyhedral_Algorithm
from ..Weightings import WeightedSubscheme
from sage.schemes.generic.algebraic_scheme import AlgebraicScheme_subscheme


def AssociatedCenter(Y: AlgebraicScheme_subscheme, method: str = "Differential") -> WeightedSubscheme:

    if method == "Differential":
        return Differential_Algorithm(Y)
    elif method == "Polyhedral":
        return Polyhedral_Algorithm(Y)
    else:
        raise ValueError(f"Unknown method '{method}'. Expected 'Differential' or 'Polyhedral'.")


