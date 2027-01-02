module
public import Resonant.Drift.Adjust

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
def factor (B : Base N) (p : Pulses N) (A₀ : Past N) (i : ℕ) (r : Controls) :=
  let P := potential B (p.dataAt B.d r) (adjusted p B.d A₀ i r) (p.H i)
  deriv P 0 - (2:ℝ) • P 0

lemma logvar (q : PulsePrep.Stage v d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hd : Geometry d) (hl : Label d D) (hi : 1 ≤ i) (hr : Box r₀) (hu : Box r₁) :
    ∃ f, FieldVariation d d.closed
        (fun t => logs 1 (W₀ i (move r₀ r₁ t)) (p.H i)) f ∧
      SupLE d f (p.H i ^ 2) ∧ EqOn f 0 (d.closed ∩ Locality.coreTube d D (p.H i)) := by
  have hh := q.built.1
  obtain ⟨f,hf,hb⟩ :=
    ((q.past i).size _ (PulsePrep.middle hh i) 0 (Nat.zero_le _) 1 hi r₀ hr).2.2 _ hu
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hb
  refine ⟨f,hf,hb,fun x hx => ?_⟩
  have ht := hf.2.1.1 x hx.1
  simp only [off_core q.past hh hd hl hx.2] at ht
  exact ht.unique (hasDerivAt_const ..)

lemma factor_rep (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hV : ∀ x ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry V) (p.H i,x))
    (hs : Virial.Regular B.d V (p.H i))
    (ht : near B (p.dataAt B.d r₀) (adjusted p B.d A₀ i r₀) Φ (p.H i) p.L T₀)
    (h₁ : Smooth B.d.closed (logs 1 (W₀ i r₀) (p.H i)))
    (h₀ : Smooth B.d.closed (W₀ i r₀ (p.H i))) :
    factor B p A₀ i r₀ = restrict B (rate B.d V (p.H i)) +
      (2/p.H i) • (restrict B (logs 1 (W₀ i r₀) (p.H i)) -
        (3:ℝ) • restrict B (W₀ i r₀ (p.H i))) := by
  have he : Realizes B (adjustedRate p B.d A₀ i r₀) (factor B p A₀ i r₀) := ht.scaled
  ext x
  rw [← he x,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,← restrict_real (B := B) (rate_cont hs) x,
    ← restrict_real (B := B) (PulsePrep.cont h₁) x,← restrict_real (B := B) (PulsePrep.cont h₀) x]
  rw [add_comm,← sub_eq_iff_eq_add]
  exact offset q (hV x x.2) x.2 r₀



def remainder (B : Base N) (T : Outside.Collar B.d) (W Y : Coeff N) (n : ℕ) (p : Pulses N)
    (A₀ : Past N) (i : ℕ) (r : Controls) :=
  factor B p A₀ i r * trial B T Y n p i - trial B T (combined W Y) n p i

lemma remainder_deriv (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (ch : Charts B p A₀ Ξ γ T₀ pwr) (s₀ : Slow.Patch B.d D T K) (hy : Slow.SeriesBound T K Y)
    (W : Coeff N) (n : ℕ) :
    ∃ C > 0, ∀ᶠ i in atTop, ∀ r u, Box r → Box u → ∃ y,
      HasDerivAt (fun t => remainder B T W Y n p A₀ i (move r u t)) y 0 ∧
        ‖y‖ ≤ C*(p.H i)^(n+1) := by
  obtain ⟨C,hC,hb⟩ := defect_deriv_bound s₀ hy n
  have hh := q.built.1
  have ht := FiniteMean.center_limit hh
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,open_slices ch hh,ht.eventually q.baseline.ref.1,
    ht.eventually (Virial.regular B.ok q.baseline.ref.1),ht.eventually small]
    with i hi hs hV hV' he r u hr hu
  obtain ⟨f,hf,h₁,h₂⟩ := logvar q B.ok s₀.label hi hr hu
  obtain ⟨g,hg,h₃,h₄⟩ := (Slow.correction q.past hh B.ok s₀.label hr hu i).2.2
  let P := trial B T Y n p i
  let L := fun x => (2/p.H i) • (restrict B x * P)
  refine ⟨L f - (3:ℝ) • L g,?_,?_⟩
  · have hf' := (PulsePrep.variation B hf).mul_const P
    have hg' := (PulsePrep.variation B hg).mul_const P
    have h := ((((hf'.const_smul (2/p.H i)).sub
      ((hg'.const_smul (2/p.H i)).const_smul (3:ℝ))).const_add
      (restrict B (rate B.d V (p.H i))*P)).sub_const (trial B T (combined W Y) n p i))
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hs r u hr hu,hf.2.2.1,hg.2.2.1] with t hu' hf' hg'
    rw [remainder,factor_rep q hV.2 hV' hu' hf' hg']
    simp only [add_mul,smul_mul_assoc,sub_mul,smul_sub,Pi.sub_apply]
    rw [smul_comm (2/p.H i) (3:ℝ)]
    rfl
  have h₀ : p.H i ∈ Ioc (0:ℝ) 1 := ⟨he.1,he.2.le⟩
  have h₅ : ‖L f‖ ≤ C*(p.H i)^(n+1) := hb _ h₀ f hf.1 h₁ h₂
  have h₆ : ‖L g‖ ≤ C*(p.H i)^(n+1) := hb _ h₀ g hg.1 h₃ h₄
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul (3:ℝ) (L g),Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith



theorem remainder_rate (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (ch : Charts B p A₀ Ξ γ T₀ pwr) (s₀ : Slow.Patch B.d D T K)
    (hw : RefBuild.Tube v B.d D T W) (hp : Preliminary B.d T W V₀)
    (hy : Slow.SeriesBound T K Y) (n : ℕ) :
    Rate p.H (remainder B T W Y n p A₀) (↑(n+1) : ℝ) := by
  obtain ⟨a,ha,h₁⟩ := approx q hv s₀ hw hp hy n
  obtain ⟨b,hb,h₂⟩ := remainder_deriv q ch s₀ hy W n
  refine ⟨max a b,lt_max_of_lt_left ha,?_⟩
  filter_upwards [h₁,h₂,at_zero ch q.built.1] with i hi hj hs
  have ht := q.built.1.1 i
  rw [Real.rpow_natCast]
  intro r hr
  constructor
  · have he : Realizes B (adjustedRate p B.d A₀ i r) (factor B p A₀ i r) := (hs r hr).scaled
    have h₃ : Realizes B (adjustedRate p B.d A₀ i r * innerSum T.ρ Y n (p.H i))
        (factor B p A₀ i r * trial B T Y n p i) := fun x => by
      rw [Pi.mul_apply,ContinuousMap.mul_apply,he x]
      exact congrArg (_ * ·) (realized s₀ hy n p i x)
    have hz := h₃.sub (realized s₀ (combined_rapid hw hy) n p i)
    exact (sup hz (by positivity) (hi r hr)).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  intro u hu
  obtain ⟨y,he,hb'⟩ := hj r u hr hu
  exact ⟨y,he,hb'.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))⟩


end Corner.Drift
