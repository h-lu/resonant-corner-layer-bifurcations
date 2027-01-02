module
public import Resonant.PolePath.Window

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
open Strip (Plane)
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def Slope (F : Plane → Z) (q : Plane) (C : ℝ) :=
  ∀ τ, ∃ d, HasDerivAt (fun t => F (path τ q t)) d 0 ∧ ‖d‖ ≤ C

lemma unlog {f : ℝ → Z} (hx : 0 < x) (hc : 0 ≤ C)
    (ha : 0 < a) (hl : a ≤ x)
    (hd : ∃ d, HasDerivAt (fun t => f (x * Real.exp t)) d 0 ∧ ‖d‖ ≤ C) :
    DifferentiableAt ℝ f x ∧ ‖deriv f x‖ ≤ C/a := by
  obtain ⟨d,hd,he⟩ := hd
  have ht := (Real.hasDerivAt_log hx.ne').sub_const (Real.log x)
  have hu : HasDerivAt f (x⁻¹ • d) x := by
    rw [← sub_self (Real.log x)] at hd
    apply (hd.scomp x ht).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with u hu
    simp only [Function.comp_apply,Real.exp_sub,Real.exp_log hu,Real.exp_log hx,
      mul_div_cancel₀ _ hx.ne']
  refine ⟨hu.differentiableAt,?_⟩
  rw [hu.deriv,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),mul_comm,← div_eq_mul_inv]
  exact div_le_div₀ hc he ha hl

lemma segment {f : ℝ → Z} (hc : 0 ≤ C) (ha : 0 < a)
    (hl : ∀ z ∈ uIcc x y, a ≤ z)
    (hd : ∀ z ∈ uIcc x y, ∃ d, HasDerivAt (fun t => f (z * Real.exp t)) d 0 ∧ ‖d‖ ≤ C) :
    ‖f y - f x‖ ≤ C/a * |y-x| := by
  have hh z hz := unlog (f := f) (ha.trans_le (hl z hz)) hc ha (hl z hz) (hd z hz)
  exact (convex_uIcc x y).norm_image_sub_le_of_norm_deriv_le (fun z hz => (hh z hz).1)
    (fun z hz => (hh z hz).2) left_mem_uIcc right_mem_uIcc

include H₀ in
lemma rectangle :
    ∃ A > 0, ∀ᶠ i in R.l, ∀ (F : Plane → Z) (C : ℝ), 0 ≤ C →
      (∀ z ∈ uIcc x (Y i), ∀ h ∈ uIcc (R.h i) (T i), Slope F (z,h) C) →
      ‖F (Y i,T i) - F (x,R.h i)‖ ≤ A*C*|Y i-x| := by
  have hx := xpos H₀
  obtain ⟨B,hB,hb⟩ := difference H₀
  refine ⟨2/x + 2*B,by positivity,?_⟩
  filter_upwards [hb,R.pos,inside_height H₀,(near H₀).eventually
    (le_mem_nhds (show x/2 < x by linarith))] with i hi hh ht hy F C hc hf
  have ht' := segment (f := fun t => F (Y i,t)) hc (half_pos hh)
    (fun z hz => (ht z hz).1) (fun z hz => hf _ right_mem_uIcc _ hz true)
  have hx' := segment (f := fun z => F (z,R.h i)) hc (half_pos hx)
    (fun _ hz => (le_min (by linarith) hy).trans hz.1)
    (fun z hz => hf _ hz _ left_mem_uIcc false)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F (Y i,R.h i)) _).trans
    ((add_le_add (ht'.trans (mul_le_mul_of_nonneg_left hi (by positivity))) hx').trans ?_)
  apply le_of_eq
  field_simp
  ring

variable {Φ Ψ : Plane → Z} {p : Plane}

structure Control (F : Plane → Z) (p : Plane) (C : ℝ) : Prop where
  val : ‖F p‖ ≤ C
  slope : Slope F p C

lemma Control.nonneg (h : Control Φ p A) : 0 ≤ A := (norm_nonneg _).trans h.val

lemma Control.congr (h : Control Φ p A) (he : Φ =ᶠ[𝓝 p] Ψ) : Control Ψ p A := by
  refine ⟨he.eq_of_nhds ▸ h.val,fun τ => ?_⟩
  obtain ⟨d,hd,hb⟩ := h.slope τ
  refine ⟨d,hd.congr_of_eventuallyEq ?_,hb⟩
  exact he.symm.comp_tendsto (show Tendsto (path τ p) (𝓝 0) (𝓝 p) by
    simpa using (ShapeSpeed.smooth_path τ p).continuous.tendsto 0)

lemma Control.add (h : Control Φ p A) (g : Control Ψ p B) :
    Control (fun q => Φ q + Ψ q) p (A+B) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add h.val g.val),fun τ => ?_⟩
  obtain ⟨a,ha,he⟩ := h.slope τ
  obtain ⟨b,hb,hf⟩ := g.slope τ
  exact ⟨a+b,ha.add hb,(norm_add_le _ _).trans (add_le_add he hf)⟩

lemma Control.one_sub {F : Plane → ℝ} (h : Control F p A) :
    Control (fun q => 1 - F q) p (1+A) := by
  refine ⟨(norm_sub_le _ _).trans (add_le_add norm_one.le h.val),fun τ => ?_⟩
  obtain ⟨a,ha,he⟩ := h.slope τ
  exact ⟨-a,ha.const_sub _,by rw [norm_neg]; linarith⟩

lemma Control.mul {F G : Plane → ℝ} (h : Control F p A) (g : Control G p B) :
    Control (fun q => F q * G q) p (A*B + A*B) := by
  have hx := h.nonneg
  have hy := g.nonneg
  constructor
  · rw [norm_mul]
    exact (mul_le_mul h.val g.val (norm_nonneg _) hx).trans (le_add_of_nonneg_right (by positivity))
  intro τ
  obtain ⟨a,ha,he⟩ := h.slope τ
  obtain ⟨b,hb,hf⟩ := g.slope τ
  refine ⟨_,ha.mul hb,?_⟩
  rw [ShapeSpeed.basepoint]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul he g.val (norm_nonneg _) hx)
    (mul_le_mul h.val hf (norm_nonneg _) hx)

end Corner.PoleSource
