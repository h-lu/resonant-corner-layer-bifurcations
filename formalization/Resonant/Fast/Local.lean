module
public import Resonant.Fast.System
public import Resonant.Control.Index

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

def LocalInput (B : Base N) (D : Set (E N)) (H : ℕ → ℝ) (G : ℕ → X B) :=
  Poly H (fun i _ => G i) ∧ ∃ c > 0, ∀ᶠ i in atTop, ∃ f,
    Realizes B f (G i) ∧ (∀ x ∈ B.d.closed, ContDiffAt ℝ 1 f x) ∧
    ∀ x ∈ B.d.closed, x ∉ Locality.strip B.d D (c*H i) → f x = 0

variable {G₀ : ℕ → X B}
lemma tame (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
    (hL : 0 < p.L) (hγ : 0 < γ) :
    Annulus.Tame (centers q.built.1) p.e ∧ Annulus.Tame (centers q.built.1) p.f := by
  obtain ⟨A,he,hf⟩ := q.trials
  obtain ⟨_,hs⟩ := q.start hL hγ
  obtain ⟨_,hw⟩ := hs.wave hv B.ok hl hu
  have hc₁ := q.tests.1 p.χ₁ (by simp)
  have hc₂ := q.tests.1 p.χ₂ (by simp)
  rw [funext he,funext hf]
  exact ⟨Annulus.first_tame A hl hc₁.1 hc₁.2.1 hw,
    Annulus.second_tame (RankOne.centers q.built.1) B A hl hc₂.1 hc₂.2.1⟩

lemma poly_of_tame (B : Base N) (hh : Down H) (he : Annulus.Tame (centers hh) Ψ) :
    Poly H (fun i _ => restrict B (Ψ i)) := by
  obtain ⟨n,hb⟩ := he.2 0
  refine ⟨-(n:ℝ),Rate.const one_pos ?_⟩
  filter_upwards [hb,he.1,hh.2.2.eventually (gt_mem_nhds zero_lt_one)] with i hi hg ht
  have hp := hh.1 i
  rw [one_mul,Real.rpow_neg hp.le,Real.rpow_natCast]
  refine sup (restrict_real (B := B) hg.continuous.continuousOn) (by positivity) fun x _ => ?_
  rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using! (hi x).trans ht.le

lemma local_product (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
    (hL : 0 < p.L) (hγ : 0 < γ) :
    LocalInput B D p.H (product B (Z B.d V) p) := by
  have hh := q.built.1
  have ht := (tame q hv hl hu hL hγ).1
  obtain ⟨a,ha⟩ := poly_of_tame B hh ht
  obtain ⟨C,hC,hb⟩ := Slow.large_scale B.ok q.baseline.ref.2.2.1
  have hs := (FiniteMean.center_limit hh).eventually (Virial.regular B.ok q.baseline.ref.1)
  have h₀ : Rate p.H (fun i _ => restrict B (Z B.d V (p.H i))) (-1) := by
    refine Rate.const hC ?_
    filter_upwards [hs,(FiniteMean.center_limit hh).eventually hb] with i hi he
    have hp := hh.1 i
    rw [Real.rpow_neg_one,← div_eq_mul_inv]
    exact sup (restrict_real (B := B)
      (fun _ hx => (hi.space hx).continuousAt.continuousWithinAt)) (by positivity) he
  refine ⟨⟨_,h₀.mul ha hh⟩,?_⟩
  obtain ⟨c,hc,hk⟩ := supported q
  refine ⟨c,hc,?_⟩
  filter_upwards [hs,ht.1] with i hi he
  have hz : ContinuousOn (Z B.d V (p.H i)) B.d.closed :=
    fun _ hx => (hi.space hx).continuousAt.continuousWithinAt
  refine ⟨Z B.d V (p.H i)*p.e i,?_,fun _ hx =>
    (hi.space hx).mul (he.contDiffAt.of_le (by simp)),fun x hx hn => ?_⟩
  · intro x
    rw [product,profile,Pi.mul_apply,ContinuousMap.mul_apply,← restrict_real (B := B) hz x,
      ← restrict_real (B := B) he.continuous.continuousOn x]
  rw [Pi.mul_apply,hk i _ hx hn,mul_zero]



def image (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (G : ℕ → X B) (i : ℕ) (r : Controls) :=
  reducedAt B p A₀ Ξ i r (G i)

lemma image_poly (hh : Down p.H) (ch : Charts B p A₀ Ξ γ T₀ pwr) (hg : LocalInput B D p.H G₀) :
    Poly p.H (image B p A₀ Ξ G₀) :=
  (ch.inverse hh).app hg.1 hh

lemma image_size (hh : Down p.H) (ch : Charts B p A₀ Ξ γ T₀ pwr)
    (hg : Rate p.H (fun i _ => emb B (G₀ i)) b) :
    Control.Size p.H (fun i r => emb B (image B p A₀ Ξ G₀ i r)) (b-p.L) := by
  obtain ⟨C,hC,h⟩ := hg
  refine ⟨4*C/3,by positivity,?_⟩
  filter_upwards [h,Drift.at_zero ch hh] with i hi hs r hr
  have hp := hh.1 i
  have ht := Real.rpow_pos_of_pos hp p.L
  have he := (hs r hr).slice.line_at.estimate (G₀ i)
  refine le_of_mul_le_mul_left ((he.trans (hi r hr).1).trans_eq ?_)
    (by positivity : 0 < 3*p.H i^p.L/4)
  rw [Real.rpow_sub hp]
  field_simp


end Corner.Fast
