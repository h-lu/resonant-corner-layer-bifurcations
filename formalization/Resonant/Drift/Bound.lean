module
public import Resonant.Drift.Frozen

@[expose] public noncomputable section
namespace Corner.Drift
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

open RefBuild
lemma global (hd : Geometry d) (hu : Weights d U) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), SupLE d (rate d U h) (C/h) := by
  obtain ⟨_,_,C,hC,hb⟩ := hu
  obtain ⟨M,hM⟩ := hd.compact.exists_bound_of_continuousOn
    (show ContinuousOn d.q d.closed from fun _ hx =>
      (hd.gap_smooth _ hx).continuousAt.continuousWithinAt)
  refine ⟨2*C*(1+|M|),by positivity,?_⟩
  filter_upwards [hb,small] with h hh ht x hx
  have hp := ht.1
  have he : |rate d U h x| ≤ 2*C * weight d h x := by
    simp only [rate,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Virial.drift]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_of_pos (zero_lt_two : (0:ℝ)<2)]
    linarith [(hh _ hx).2,abs_nonneg (logD 1 (fun t => Corner.Z d U t x) h)]
  refine he.trans ?_
  rw [weight]
  have hq : |d.q x| ≤ |M| := by simpa using (hM _ hx).trans (le_abs_self M)
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',one_mul]
  exact add_le_add ht.2.le hq

lemma core (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) (hw : Reference v d D V) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ d.closed, x ∈ Locality.coreTube d D h →
      |rate d U h x - rate d V h x| ≤ 3*h^n := by
  have he : Locality.Linked v d d D U V :=
    ⟨hd,hd,hl,hl,fun _ _ _ => rfl,fun _ _ _ => rfl,hu,hw⟩
  filter_upwards [he.coreTube hv n] with h hi x hx hk
  obtain ⟨h₁,h₂⟩ := hi x hk hx hx
  simp only [rate,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂]

lemma frozen_bound (q : PulsePrep.Stage v d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hd : Geometry d) (hl : Label d D) :
    ∀ᶠ i in atTop, ∀ r, Box r →
      SupLE d (adjustedRate p d A₀ i r - rate d V (p.H i)) (8*p.H i) := by
  have hh := q.built.1
  filter_upwards [eventually_ge_atTop 1,(FiniteMean.center_limit hh).eventually q.baseline.ref.1]
    with i hi he r hr x hx
  have h₀ := (Slow.correction q.past hh hd hl hr hr i).2.1 x hx
  have h₁ := ((q.past i).size _ (PulsePrep.middle hh i) 0 (Nat.zero_le _) 1 hi r hr).2.1 x hx
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h₁
  have hp := hh.1 i
  rw [Pi.sub_apply,offset q (he.2 x hx) hx r,abs_mul,abs_of_pos (by positivity : 0 < 2/p.H i)]
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left (abs_sub ..) (zero_le_two (α := ℝ))).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith


end Corner.Drift
