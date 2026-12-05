import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152149_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152149_aux

theorem PEqualNP.Outside.L_meta_152149 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9570879363743914 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152149_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152149_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
