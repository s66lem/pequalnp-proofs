import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153575_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [3, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153575_aux

theorem PEqualNP.Outside.L_meta_153575 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743249075830783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_153575_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153575_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
