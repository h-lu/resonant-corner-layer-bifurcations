module
public import Resonant.WindowRate.Sign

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

def fraction (v : Normal) (x y : ℝ) := (ratioAt v x y * x)^2 / v.a

lemma center (P : Spot v Y x y) (hy : 0 < y) (S : Scheme v Y L p) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), 0 < (label Y x y R).1 ∧
      CenterAt L (height S x y R) (label Y x y R).1 (label Y x y R).2 := by
  filter_upwards [P.usable S,(goes_up hy tendsto_id).eventually (eventually_gt_atTop 0)]
    with R hu hh
  exact ⟨hu.1,hu.2.1,hh,hu.2.2⟩

lemma compact_sector (P : Spot v Y x y) (S : Scheme v Y L p) (hf : fraction v x y ∈ outer) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ outer ∧
      ∀ᶠ R in 𝓝[>] (0:ℝ), anglePart v Y (height S x y R) (label Y x y R).1 ∈ K := by
  have ho : IsOpen outer := isOpen_Ioo.union isOpen_Ioo
  obtain ⟨a,b,_,hn,hs⟩ := exists_Icc_mem_subset_of_mem_nhds (ho.mem_nhds hf)
  exact ⟨Icc a b,isCompact_Icc,hs,((P.scaled_momentum S).pow 2 |>.div_const v.a).eventually hn⟩

lemma tiles (P : Spot v Y x y) (hρ : 0 < Y.ρ) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), (x,y) ∈ (rows Y hρ).tile R (label Y x y R) :=
  eventually_mem_nhdsWithin.mono fun _ h =>
    ⟨lies (mul_pos h hρ) P.x_pos.le,lies h P.y_nonneg⟩

namespace Passage
variable {d₂ : Data 2} {U₂ : Family 2} {f₂ : Field 2}
    {d₃ : Data 3} {U₃ : Family 3} {f₃ : Field 3}

theorem plane (F : Passage v Y L ψ d₂ U₂ f₂ A M θ p T C₀) (S : Scheme v Y L p)
    (hy : Y.toroidal = false) (P : Spot v Y x 0) :
    factor Y ≤ score S (row Y P.rho) d₂ A M θ x := by
  have ht : ∀ᶠ R in 𝓝[>] (0:ℝ), x ∈ (row Y P.rho).tile R (label Y x 0 R) :=
    eventually_mem_nhdsWithin.mono fun _ h => lies (mul_pos h P.rho) P.x_pos.le
  suffices h : (1:ℕ) * factor Y ≤ score S (row Y P.rho) d₂ A M θ x by simpa using h
  apply afford S _ (label Y x 0) ht (P.opens S) (P.fits S)
  filter_upwards [P.usable S,(P.to_zero S).eventually (F.linear hy)] with R hu hl
  have he : (label Y x 0 R).2 = 0 := by simp [label,floorIndex]
  exact_mod_cast hl _ hu.1 hu.2.1 (he ▸ hu.2.2)

theorem primary (F : Passage v Y L ψ d₃ U₃ f₃ A M θ p T C₀) (S : Scheme v Y L p)
    (ht : Y.toroidal = true) (hg : gen = true → SimpleFolds d₃)
    (P : Spot v Y x y) (hy : 0 < y) :
    (if gen then (2:ℝ≥0∞) else 1) * factor Y ≤ score S (rows Y P.rho) d₃ A M θ (x,y) := by
  have hh := afford S (rows Y P.rho) (d := d₃) (A := A) (M := M) (θ := θ)
    (w := if gen then 2 else 1) (label Y x y) (tiles P _) (P.opens S) (P.fits S)
  apply le_trans _ (hh ?_)
  · cases gen <;> simp
  filter_upwards [center P hy S,(P.to_zero S).eventually (F.basic ht hg)] with R hc hl
  have hb := hl _ _ hc.1 hc.2
  change (↑(if gen then 2 else 1 : ℕ) : ℕ∞) ≤ (localSet d₃ A M θ (height S x y R) p).encard
  cases gen <;> simpa using hb

theorem outer_score (F : Passage v Y L ψ d₃ U₃ f₃ A M θ p T C₀) (S : Scheme v Y L p)
    (ht : Y.toroidal = true) (hi : Interaction v Y L ψ) (hf : SimpleFolds d₃)
    (P : Spot v Y x y) (hy : 0 < y) (hs : fraction v x y ∈ outer) :
    4 * factor Y ≤ score S (rows Y P.rho) d₃ A M θ (x,y) := by
  obtain ⟨K,hk,hk',he⟩ := compact_sector P S hs
  have hh := afford S (rows Y P.rho) (d := d₃) (A := A) (M := M) (θ := θ)
    (w := 4) (label Y x y) (tiles P _) (P.opens S) (P.fits S)
  apply le_trans _ (hh ?_)
  · simp
  filter_upwards [center P hy S,he,(P.to_zero S).eventually (F.extra ht hi hf hk hk')]
    with R hc hs hl
  exact_mod_cast hl _ _ hc.1 hc.2 hs

end Passage

end Corner.WindowRate
