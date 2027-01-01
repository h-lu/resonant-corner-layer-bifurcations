module
public import Resonant.Fast.Tail

@[expose] public noncomputable section
namespace Corner.Fast
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}
open Zoom
variable {δ : ℝ}
open Locality Outside
variable {R R₀ : ℝ}
variable {G₀ : ℕ → X B}

lemma variation (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hl : Label B.d D) (ch : Charts B p A₀ Ξ γ T₀ pwr) :
    ∀ᶠ j in (indexed q.built.1 ControlLine).l,
      HasDerivAt (line (potential B p A₀) j) (Control.slope (potential B p A₀) j) 0 ∧
      ∀ x : B.d.closed, |Control.slope (potential B p A₀) j x| ≤ 2*p.H j.1 ∧
        (x.val ∈ coreTube B.d D (p.H j.1) → Control.slope (potential B p A₀) j x = 0) := by
  have hh := q.built.1
  apply indexed_iff.mpr
  filter_upwards [Drift.open_slices ch hh,
    (FiniteMean.center_limit hh).eventually (Virial.regular B.ok q.baseline.ref.1)]
    with i hi hz j
  obtain ⟨f,hf,hb,he⟩ := (Slow.correction q.past hh B.ok hl j.1.2 j.2.2 i).2.2
  have hp := hh.1 i
  have hc : ContinuousOn (Z B.d V (p.H i)) B.d.closed := fun _ hx =>
    (hz.space hx).continuousAt.continuousWithinAt
  have hv : HasDerivAt (line (potential B p A₀) (i,j)) ((2/p.H i) • restrict B f) 0 := by
    refine (((PulsePrep.variation B hf).const_smul (2/p.H i)).const_add
      (restrict B (Z B.d V (p.H i)))).congr_of_eventuallyEq ?_
    filter_upwards [hi _ _ j.1.2 j.2.2,hf.2.2.1] with t ht hs
    have h₁ : Realizes B (Slow.frozen B.d p A₀ i (alongControl j t))
        (line (potential B p A₀) (i,j) t) := ht.center
    ext x
    rw [← h₁ x,Slow.potential_eq q.past hh,ContinuousMap.add_apply,
      ← restrict_real (B := B) hc x,Pi.smul_apply,ContinuousMap.smul_apply,
      ← Locality.read_sample B (PulsePrep.cont hs) x]
    rfl
  refine ⟨hv.differentiableAt.hasDerivAt,fun x => ?_⟩
  rw [Control.slope,hv.deriv,ContinuousMap.smul_apply,smul_eq_mul,
    ← restrict_real (B := B) (PulsePrep.cont hf.1) x]
  constructor
  · rw [abs_mul,abs_of_pos (by positivity : 0 < 2/p.H i)]
    exact (mul_le_mul_of_nonneg_left (hb _ x.2) (by positivity :
      0 ≤ 2/p.H i)).trans_eq (by field_simp)
  intro hx
  rw [he (show x.val ∈ B.d.closed ∩ Locality.coreTube B.d D (p.H i) from ⟨x.2,hx⟩)]
  exact mul_zero _

lemma product_flat (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hL : 0 < p.L)
    (ch : Charts B p A₀ Ξ γ T₀ pwr) (hg : LocalInput B D p.H G₀) :
    Away.Cost (indexed q.built.1 ControlLine) true
      (fun j => Control.slope (potential B p A₀) j * point (image B p A₀ Ξ G₀) j) := by
  have hh := q.built.1
  change ∀ b : ℝ, ∀ᶠ j in (indexed hh ControlLine).l, ‖Control.slope (potential B p A₀) j * point (image B p A₀ Ξ G₀) j‖ ≤ p.H j.1 ^ b
  intro b
  apply indexed_iff.mpr
  filter_upwards [indexed_iff.mp (variation q hl ch),image_tail q hv hl hL ch hg b,
    hh.2.2.eventually (gt_mem_nhds (half_pos zero_lt_one))] with i hi ht hp j
  have h₀ := hh.1 i
  apply (ContinuousMap.norm_le _ (Real.rpow_nonneg h₀.le _)).mpr
  intro x
  rw [ContinuousMap.mul_apply,Real.norm_eq_abs,abs_mul]
  by_cases hx : x.val ∈ coreTube B.d D (p.H i)
  · rw [(hi j |>.2 x).2 hx,abs_zero,zero_mul]
    exact Real.rpow_nonneg h₀.le _
  refine (mul_le_of_le_one_left (abs_nonneg _) ((hi j |>.2 x).1.trans
    (show 2*p.H i ≤ 1 by linarith))).trans (ht _ j.1.2 x hx)


end Corner.Fast
