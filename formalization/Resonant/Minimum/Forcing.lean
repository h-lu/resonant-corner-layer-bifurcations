module
public import Resonant.Slope.Result
public import Resonant.Control.Cubic
public import Resonant.Dilation.Physical

@[expose] public noncomputable section
namespace Corner.Minimum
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
variable {κ θ β : ℝ} {σ : ℕ → ℝ}
open Slope

lemma drive_poly (B : Base N) (hh : Down H) (ht : Annulus.Tame (centers hh) Ψ)
    (hs : ∀ i, |σ i| = H i^2) :
    Poly H (fun i _ => restrict B (σ i • Lap (Ψ i))) := by
  obtain ⟨n,hb⟩ := ht.2 2
  have hc := Annulus.cost_nn N
  refine ⟨-(n:ℝ),Rate.const (show 0 < Annulus.cost N+1 by positivity) ?_⟩
  filter_upwards [hb,ht.1,hh.2.2.eventually (gt_mem_nhds zero_lt_one)] with i hi hg he
  have hp := hh.1 i
  have hu : H i ≤ 1 := le_of_lt he
  rw [Real.rpow_neg hp.le,Real.rpow_natCast,← div_eq_mul_inv]
  refine Corner.Complement.sup (f := σ i • Lap (Ψ i)) (restrict_real (B := B)
    (continuous_const.smul (Annulus.lap_reg hg).continuous).continuousOn) (by positivity) ?_
  intro x _
  have hl : |Lap (Ψ i) x| ≤ Annulus.cost N * ‖iteratedFDeriv ℝ 2 (Ψ i) x‖ := by
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.zero_add] using
      Annulus.lap_jet hg x 0
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,hs]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hp.le hu)).trans (hl.trans ?_)
  rw [le_div_iff₀ (by positivity),mul_assoc,mul_comm _ (H i^n)]
  exact (mul_le_of_le_one_right hc ((hi x).trans hu)).trans (le_add_of_nonneg_right one_pos.le)

lemma trial_poly (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
    (hL : 0 < p.L) (hγ : 0 < γ) : Poly p.H (trial B p) := by
  have hh := q.built.1
  obtain ⟨he,hf⟩ := Fast.tame q hv hl hu hL hγ
  have h₁ : Poly p.H (fun i _ => Fast.drive B p i) :=
    drive_poly (σ := fun i => -(p.H i^2)) B hh he
      (fun _ => by rw [abs_neg,abs_of_nonneg (sq_nonneg _)])
  have h₂ : Poly p.H (fun i _ => slow B p i) :=
    drive_poly (σ := fun i => p.H i^2) B hh hf (fun _ => abs_of_nonneg (sq_nonneg _))
  exact (h₁.smul ((Rate.power hh p.D₀).mul (fst_rate _) hh).poly hh).sub
    (h₂.smul (snd_rate _).poly hh) hh

def force (B : Base N) (p : Pulses N) (A₀ : Past N) (i : ℕ) (r : Controls) (t : ℝ) :=
  (p.nu i)⁻¹ • Slope.source B p A₀ i r t

theorem forcing (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
    (hL : 0 < p.L) (hγ : 0 < γ) (ch : Charts B p A₀ Ξ γ T₀ pwr) :
    Track q.built.1 (force B p A₀) := by
  have hh := q.built.1
  have h₀ : Track hh (Slope.source B p A₀) := Track.tame (ch.paths hh).error
  unfold force
  apply Track.mk
  · filter_upwards [h₀.regular] with i hi r u hr hu
    exact (hi r u hr hu).mono fun _ ha => (contDiffAt_const (c := (p.nu i)⁻¹)).smul ha
  intro k
  simp only [iteratedDeriv_fun_const_smul_field]
  exact (((rest_rate q k 0).poly.add (trial_poly q hv hl hu hL hγ) hh).congr
    (Slope.split q hv hl hu hL hγ ch k))


end Corner.Minimum
