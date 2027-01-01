module
public import Resonant.WindowArea.Length
public import Resonant.Folds.Result

@[expose] public noncomputable section
namespace Corner.WindowArea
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
open WindowRate
open scoped Real
variable {q : ℝ × ℝ → ℝ≥0∞} {w : ℝ≥0∞}
variable {d₃ : Data 3} {U₃ : Family 3} {f₃ : Field 3}
    {d₂ : Data 2} {U₂ : Family 2} {f₂ : Field 2}
variable {K₀ : Set (E N)} {g : Field N} {P : Revolution} {G : Placement}

structure Change (d : Data N) (g : Field N) : Prop where
  smooth : Smooth d.closed g
  sign : ∀ x ∈ d.closed, (0 < (d.perturb g).q x ↔ 0 < d.q x)
  surface : (d.perturb g).surface = d.surface
  near : ∀ x ∈ d.surface, (d.perturb g).q =ᶠ[𝓝 x] d.q

lemma changes (hd : Geometry d) (hk : TestBall d K₀) (hg : g ∈ Changes d K₀) :
    Change d g := by
  have he (x : E N) (hx : x ∈ d.closed) : 0 < (d.perturb g).q x ↔ 0 < d.q x := by
    change 0 < d.q x + g x ↔ _
    by_cases hm : x ∈ K₀
    · have hh := abs_lt.mp (hg.2.2 x hx x hm)
      rcases le_total 0 (d.q x) with h|h
      · rw [abs_of_nonneg h] at hh
        constructor <;> intro <;> linarith
      rw [abs_of_nonpos h] at hh
      constructor <;> intro <;> linarith
    rw [hg.2.1 (show x ∈ d.closed \ K₀ from ⟨hx,hm⟩),Pi.zero_apply,add_zero]
  have hl (x : E N) (hx : x ∈ d.surface) : (d.perturb g).q =ᶠ[𝓝 x] d.q := by
    obtain ⟨a,r,_,hr⟩ := hk.1
    have hn : x ∈ K₀ᶜ := fun h => (hk.2 h).2 hx
    have hc : IsClosed K₀ := by rw [hr]; exact isClosed_closedBall
    filter_upwards [hc.isOpen_compl.mem_nhds hn,hd.isOpen.mem_nhds (hd.surface_subset hx)]
      with y hy hz
    change d.q y + g y = d.q y
    rw [hg.2.1 (show y ∈ d.closed \ K₀ from ⟨subset_closure hz,hy⟩),Pi.zero_apply,add_zero]
  refine ⟨hg.1,he,Subset.antisymm ?_ ?_,hl⟩
  · intro x hx
    have hz : d.q x + g x = 0 := hx.2
    by_cases hm : x ∈ K₀
    · have hh := hg.2.2 x hx.1 x hm
      rw [show g x = -d.q x by linarith,abs_neg] at hh
      linarith [abs_nonneg (d.q x)]
    rw [hg.2.1 (show x ∈ d.closed \ K₀ from ⟨hx.1,hm⟩),Pi.zero_apply,add_zero] at hz
    exact ⟨hx.1,hz⟩
  intro x hx
  exact ⟨hx.1,(hl _ hx).eq_of_nhds.trans hx.2⟩

namespace Change
variable (chg : Change d g)
include chg

lemma kappa {x : E N} (hx : x ∈ d.surface) : (d.perturb g).κ x = d.κ x := by
  unfold Data.κ gradient
  rw [(chg.near x hx).fderiv_eq]

lemma atR {x : E N} (hx : x ∈ d.surface) (r : ℝ) :
    (d.perturb g).atR x r = d.atR x r := by
  unfold Data.atR Data.normal
  rw [chg.kappa hx]
  unfold gradient
  rw [(chg.near x hx).fderiv_eq]

lemma tubular (hd : Geometry d) : Tubular (d.perturb g) := by
  obtain ⟨hp,R,hR,r,y,hl,hr⟩ := hd.tube
  refine ⟨hp,R,hR,r,y,?_⟩
  rw [chg.surface]
  constructor
  · intro x hx
    obtain ⟨ha,hb,hc,hy,he,hf,hu,hs⟩ := hl _ hx
    exact ⟨ha,hb,hc,hy,by rw [chg.atR hy,← he],hf,hu,
      hs.trans (chg.sign _ (subset_closure ha)).symm⟩
  intro z hz t ht
  rw [chg.atR hz]
  exact hr _ hz _ ht

lemma geometry (hd : Geometry d) : Geometry (d.perturb g) := by
  refine ⟨hd.dim,hd.domain,hd.mean_smooth,fun x hx => (hd.gap_smooth x hx).add (chg.smooth x hx),
    ?_,?_,?_,?_,chg.tubular hd⟩
  · rw [chg.surface]; exact hd.surface_nonempty
  · rw [chg.surface]; exact hd.surface_compact
  · rw [chg.surface]; exact hd.surface_subset
  rw [chg.surface]
  intro x hx
  rw [chg.kappa hx]
  exact hd.positive x hx

end Change

end Corner.WindowArea
