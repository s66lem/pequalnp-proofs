import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155632_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [5]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [2, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155632_aux

theorem PEqualNP.Outside.L_meta_155632 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157442766481936384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155632_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155632_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
