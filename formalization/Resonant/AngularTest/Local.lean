module
public import Resonant.AngularTest.Estimate

@[expose] public noncomputable section
namespace Corner.AngularTest
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d₀ A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
open SmallBand
open Carrier (Circular)
variable {U V : Wave} {F G : Line} {d d₁ d₂ : ℝ → ℂ} {e e₁ e₂ : Meridian.H}
open GroundSlice
open SmallEnergy
variable {u' w' w'' f' : graph S.A} {R : Strip.Field}
open AngularCut
variable {L₀ R₀ R₁ r₀ r₁ T₀ E₀ : ℝ}

structure Sample (v : Normal) (S : Scale) (γ C D A E₀ : ℝ) (k : ℕ)
    (M : Cylinder) (h : ℝ) (m : ℕ) (d : ℝ → ℂ) : Prop where
  model : ModelSmooth M
  factor : Rungs.constant M ≤ D
  tests : GroundForm.Estimates h E₀ k (Strip.correction S M h)
  circ : Circular d
  pieces : ∃ f w : graph S.A, State v S M h m γ C D f w ∧ Sizes M h A f w ∧
    Rep (J S.A f) (pureWave S d) ∧ ∃ V, rapidWave V ∧ Rep (J S.A w) V

def measured (S : Scale) (hd : Circular d) := ‖X S.A (pureVec S hd)‖

theorem Sample.local_test (P₀ : Sample v S γ C D A E₀ k M h m d₁) (K : Gate F B)
    (hd : Circular d) (ha : Fixed F d)
    (ht : ∀ x ∈ Icc 0 period, ‖d x‖ ≤ T₀)
    (hl : ∀ x ∈ Icc 0 period, ‖complexify F x * d₁ x‖ ≤ L₀)
    (hs : h*D*B ≤ 1) :
    |AngularCut.test d d₁| ≤ rate v S γ C D A B E₀ k T₀ (measured S hd) L₀ h := by
  obtain ⟨f,w,H,hz,hf,V,hv,hw⟩ := P₀.pieces
  have hc := K.toWindow
  obtain ⟨f',hf'⟩ := exists_mask hc hf (rapid S P₀.circ)
  obtain ⟨w',hw'⟩ := exists_mask hc hw hv
  obtain ⟨w'',hw''⟩ := exists_mask hc (show Rep (J S.A w') (point F V) by rw [hw'.val]; exact hc.rep hw)
    (hc.rapid_point hv)
  have hv' : Rep (J S.A f') (pureWave S (complexify F*d₁)) := by rw [hf'.val]; exact hc.pure hf
  have hh : |h*M.ρ*B| ≤ 1 := by
    rw [abs_of_pos (mul_pos (mul_pos H.hpos H.valid.rho) K.pos)]
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H.length H.hpos.le) K.pos.le) hs
  have hy := localized H K hz P₀.model P₀.factor P₀.tests hh hf' (bottom hv') hw' hw''
  have hg := represents S hd
  apply (estimate H K hf hd ha hg hf' hw' hy).trans
  refine bound_mono H.sharp.pos H.size H.hpos (size_nn ..) (size_nn ..)
    (size_bound H.ground H.hpos H.valid.rho H.length hg ht le_rfl)
    (size_bound H.ground H.hpos H.valid.rho H.length hv' hl ?_)
  have ht' : ‖J S.A f‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    simpa [Rayleigh.mass] using H.mass_le
  exact (derivative_bound hc K.one K.bound hf').trans
    (add_le_add hz.angle (mul_le_of_le_one_right K.pos.le ht'))

lemma Sample.angular (P₀ : Sample v S γ C D A E₀ k M h m d) :
    (∫ x in (0:ℝ)..period, ‖deriv d x‖^2) ≤ A^2 := by
  obtain ⟨f,w,_,hz,hf,_⟩ := P₀.pieces
  rw [← pure_sq (pure_x P₀.circ hf)]
  exact pow_le_pow_left₀ (norm_nonneg _) hz.angle _

lemma Sample.unit (P₀ : Sample v S γ C D A E₀ k M h m d) :
    1 - (A*h)^2 ≤ (∫ x in (0:ℝ)..period, ‖d x‖^2) := by
  obtain ⟨f,w,H,hz,hf,_⟩ := P₀.pieces
  rw [← pure_sq hf]
  have hm := H.mass
  rw [Rayleigh.mass,Rayleigh.mass] at hm
  linarith only [hm,pow_le_pow_left₀ (norm_nonneg _) hz.small 2]

end Corner.AngularTest
