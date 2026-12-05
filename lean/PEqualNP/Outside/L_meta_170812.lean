import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170812_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_170812_aux

theorem PEqualNP.Outside.L_meta_170812 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (522141503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_170812_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170812_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
