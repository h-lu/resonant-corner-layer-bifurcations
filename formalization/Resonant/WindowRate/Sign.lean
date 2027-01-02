module
public import Resonant.WindowRate.Passage

@[expose] public noncomputable section
namespace Corner.WindowRate
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {Y : Cylinder} {L : Levels} {ψ : Traveling}
    {N k n m j i M : ℕ} {a b c r s t C A B H p θ ε δ ρ η h x y D : ℝ}
    {d : Data N} {U : Family N} {f : Field N} {σ : Bool}
open Centers MeanWindow SingularPatch
open scoped ENNReal
open WindowGap
variable {ι X : Type} {I : Set ℝ} {V : ι → Set ℝ} {R : ℝ} {z : ℕ → ℕ → ℝ}
open WindowSum
variable {S : Scheme v Y L p} {T C₀ : ℝ} {gen : Bool} {K : Set ℝ}

def outer := Ioo (0:ℝ) (1/4) ∪ Ioo (3/4:ℝ) 1
def anglePart (v : Normal) (Y : Cylinder) (H : ℝ) (n : ℕ) :=
  (meridianK Y H n)^2 / v.a

lemma outer_away : outer ⊆ Ioo 0 1 \ ({1/4,3/4}:Set ℝ) := by
  intro s hs
  simp only [outer,mem_union,mem_Ioo] at hs
  simp only [Set.mem_sdiff,mem_Ioo,mem_insert_iff,mem_singleton_iff]
  rw [not_or]
  rcases hs with h|h <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

lemma favorable (hs : s ∈ outer) (h : SectorSign s B C) : 0 < B+C :=
  h.1 (hs.imp (fun h => h.2) (fun h => h.1))

namespace Passage
variable (F : Passage v Y L ψ d U f A M θ p T C₀)
include F

lemma sign (hy : Y.toroidal = true) (hi : Interaction v Y L ψ)
    (hk : IsCompact K) (hk' : K ⊆ outer) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, CenterAt L h n m →
      anglePart v Y h n ∈ K → ∀ B C, Coefficients v Y h m (ψ h n m) B C → 0 < B+C := by
  obtain ⟨_,_,_,_,B,C,hc,_,_,hs⟩ := hi
  filter_upwards [Quartic.centers F.calibration F.smooth hy F.waves (F.separate hy),hc,
    hs K hk (hk'.trans outer_away)] with h hu hc hs n m hn ht b c hb
  obtain ⟨hA,hf⟩ := hu n m hn
  obtain ⟨w,z,_,hz⟩ := hA.coefficients hf
  obtain ⟨he,he'⟩ := hz _ _ (hc n m hn).1
  obtain ⟨hl,hl'⟩ := hz _ _ hb
  rw [hl,hl',← he,← he']
  exact favorable (hk' ht) (hs n m hn ht)

lemma basic (hy : Y.toroidal = true) (hf : gen = true → SimpleFolds d) :
    ∀ᶠ H in 𝓝[>] (0:ℝ), ∀ n m, 0 < n → CenterAt L H n m →
      (if gen then 2 else 1) ≤ (localSet d A M θ H p).encard := by
  filter_upwards [eventually_mem_nhdsWithin,F.windows,F.regular] with H hH he hu n m hn hc
  have h := he n m hn hc.1 hc.2.2
  rw [hy,ite_eq_left rfl] at h
  obtain ⟨B,C,_,hB,hC,_,hw⟩ := h hc.2.1
  cases gen
  · exact SingularPatch.one hH (show valid true 4 B C from ⟨rfl,hB,hC⟩) hw
  rcases hC.lt_or_gt with hl|hl
  · exact SingularPatch.two hH (hf rfl) hB hl hw
  exact le_trans (by norm_num : (2:ℕ∞) ≤ 4) (SingularPatch.four hH F.geom (hf rfl) hu hl hw)

lemma extra (hy : Y.toroidal = true) (hi : Interaction v Y L ψ) (hf : SimpleFolds d)
    (hk : IsCompact K) (hk' : K ⊆ outer) :
    ∀ᶠ H in 𝓝[>] (0:ℝ), ∀ n m, 0 < n → CenterAt L H n m →
      anglePart v Y H n ∈ K → 4 ≤ (localSet d A M θ H p).encard := by
  filter_upwards [eventually_mem_nhdsWithin,F.windows,F.regular,F.sign hy hi hk hk']
    with H hH he hu hs n m hn hc ht
  have h := he n m hn hc.1 hc.2.2
  rw [hy,ite_eq_left rfl] at h
  obtain ⟨B,C,hc',_,_,_,hw⟩ := h hc.2.1
  exact SingularPatch.four hH F.geom hf hu (hs n m hc ht _ _ hc') hw

end Passage

end Corner.WindowRate
