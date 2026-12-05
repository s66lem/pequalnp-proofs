import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165182_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_165182_aux

theorem PEqualNP.Outside.L_meta_165182 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085364194734243068 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_165182_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165182_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
