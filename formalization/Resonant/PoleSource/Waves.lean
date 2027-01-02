module
public import Resonant.PoleSource.Envelope

@[expose] public noncomputable section
namespace Corner.PoleSource
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (Block)
open Away (Regime)
variable {P : Revolution} {G : Block v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (Double Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : Double G K x R N D s σ Y T)
open ShapeSpeed (path)
open PolePath
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Strip (Plane)

open Meridian
open ShapeFrame (waves)

include H₀
lemma uniform :
    ∃ C > 0, ∀ᶠ i in R.l, ∀ r ∈ uIcc x (Y i), ∀ h ∈ uIcc (R.h i) (T i),
      PairFrame v (G.Y r) (G.levels r) h (N i) (D i) (waves G r h (N i) (D i)) ∧
      ∀ z w, Control (envelope G (N i) (D i) z w) (r,h) C := by
  obtain ⟨c,hc,_,_,ε,hε,_,hs,_,_,_,hb⟩ := ShapeExpansion.bounds G K
    (domain H₀).compact (inside H₀)
  obtain ⟨A,hA,ha⟩ := hb 0 0 0 0
  obtain ⟨B,hB,hb'⟩ := hb 0 0 0 1
  obtain ⟨C,hC,hd⟩ := hb 0 0 1 0
  refine ⟨A+B+C,by positivity,?_⟩
  filter_upwards [small H₀ ha,small H₀ hb',small H₀ hd,window H₀ hc,
    small H₀ (Ioo_mem_nhdsGT hε)] with i h₀ h₁ h₂ he ht r hr h hh
  obtain ⟨hk,_,hl,hn,hv⟩ := he r hr h hh
  obtain ⟨hf,hg⟩ := (hs _ hk _ (ht _ hh)).2 _ _ hl hn
  exact ⟨hf,controlled (G := G) (n := N i) (m := D i) hg
    (h₀ _ hh _ hk _ _ hl hn) (h₁ _ hh _ hk _ _ hl hn) (h₂ _ hh _ hk _ _ hl hn)
    hA hB hC hv⟩

omit H₀
structure Unit (f : Wave) : Prop where
  rapid : rapidWave f
  norm : waveNorm f = 1

lemma unit_of_frame {f : Wave} (hf : PairFrame v M L h n m f) : Unit f :=
  ⟨hf.1,by rw [waveNorm,hf.2.1,Complex.one_re,Real.sqrt_one]⟩

lemma restore {α β γ ζ : ℂ} (he : ‖ζ‖ = 1)
    (hp : Pair (ζ*α - γ) (ζ*β - γ) δ A) (hg : ‖γ‖ ≤ B) :
    Pair α β δ (A+B) := by
  have hn : 0 ≤ B := (norm_nonneg _).trans hg
  have hy (a : ℂ) (ha : ‖ζ*a - γ‖ ≤ A) : ‖a‖ ≤ A+B := by
    have ht := (norm_add_le (ζ*a-γ) γ).trans (add_le_add ha hg)
    rwa [sub_add_cancel,norm_mul,he,one_mul] at ht
  refine ⟨hy α hp.left,hy β hp.right,?_⟩
  have ht := hp.diff
  rw [sub_sub_sub_cancel_right,← mul_sub,norm_mul,he,one_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hn) (abs_nonneg _))

include H₀
lemma waves_pair :
    ∃ A > 0, ∀ᶠ i in R.l,
      let u := waves G x (R.h i) (N i) (D i)
      let w := waves G (Y i) (T i) (N i) (D i)
      Unit u ∧ Unit w ∧ ∀ z a, Pair (u z a) (w z a) (Y i-x) A := by
  obtain ⟨C,hC,hc⟩ := uniform H₀
  obtain ⟨A,hA,ha⟩ := compare (Φ := fun i => envelope G (N i) (D i)) H₀ hC
    (hc.mono fun _ hi r hr h hh => (hi r hr h hh).2)
  obtain ⟨B,hB,hb⟩ := fast (axial_rapid G.cal.smooth G.cal.tail) 0
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hc,ha] with i hi he
  refine ⟨unit_of_frame (hi _ left_mem_uIcc _ left_mem_uIcc).1,
    unit_of_frame (hi _ right_mem_uIcc _ right_mem_uIcc).1,fun z a => ?_⟩
  have hv := hb z a
  rw [pow_zero,one_mul] at hv
  exact restore (Orbit.phase_norm (-(N i*a))) (he z a) hv

end Corner.PoleSource
