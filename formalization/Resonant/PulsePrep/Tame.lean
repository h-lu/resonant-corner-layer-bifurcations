module
public import Resonant.PulsePrep.Pair

@[expose] public noncomputable section
namespace Corner.PulsePrep
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside Annulus FiniteMean Passage Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η χ₁ χ₂ G F : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ} {Y : Set (Field N)}
  {p : Pulses N} {A₀ W : Past N} {T : Collar d} {B K M R δ : ℝ} {i k n j : ℕ}
variable {A : Frame d D ρ} {u : Field N} {P : Coeff N} {α β : ℝ}
open Folds Reduce Locality
variable {B₀ : Base N} {Z₀ : ℝ → Field N} {Ξ : ℕ → Controls → ScalarChart N}
  {p₀ : ℝ} {u₀ w₀ : Controls}

def PolynomialTest (d : Data N) (H : ℕ → ℝ) (Ψ : ℕ → Field N) :=
  ∃ n : ℕ, ∀ᶠ i in atTop, ContinuousOn (Ψ i) d.closed ∧ (H i)^n * norm₂ d (Ψ i) ≤ 1

lemma test_bound (hd : Geometry d) (hh : Down H)
    (ht : Tame (RankOne.centers hh) Ψ) :
    PolynomialTest d H (fun i => fast (H i) (Ψ i)) := by
  obtain ⟨n,hn⟩ := ht.2 2
  let C := Annulus.cost N
  let R := Real.sqrt (volume.real d.Ω)
  have hc : 0 ≤ C := cost_nn N
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hp : Tendsto (fun i => C*H i*R) atTop (𝓝 0) := by
    simpa using (hh.2.2.const_mul C).mul_const R
  refine ⟨n,?_⟩
  filter_upwards [ht.1,hn,hp.eventually (gt_mem_nhds zero_lt_one),
    hh.2.2.eventually (gt_mem_nhds zero_lt_one)] with i hi hb h₁ h₂
  have he := hh.1 i
  have hs : H i ≤ 1 := le_of_lt h₂
  have hj : SupLE d (fast (H i) (Ψ i)) (C*H i / H i ^ n) := by
    intro x _
    have hl : |Lap (Ψ i) x| ≤ C * ‖iteratedFDeriv ℝ 2 (Ψ i) x‖ := by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.zero_add] using lap_jet hi x 0
    rw [fast,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ he.le hs)).trans (hl.trans ?_)
    rw [le_div_iff₀ (by positivity),mul_assoc,mul_comm _ (H i^n)]
    exact mul_le_mul_of_nonneg_left (hb x) hc
  refine ⟨(continuous_const.mul (lap_reg hi).continuous).continuousOn,?_⟩
  refine (mul_le_mul_of_nonneg_left (volume_bound hd (by positivity) hj) (by positivity)).trans ?_
  rw [← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero n he.ne')]
  exact le_of_lt h₁

lemma Stage.polynomial (q : Stage v d D U V γ ρ Y p a d₀ J₂ A₀ W)
    (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) (hL : 0 < p.L) (hγ : 0 < γ) :
    PolynomialTest d p.H (fun i => fast (p.H i) (p.e i)) ∧
    PolynomialTest d p.H (fun i => fast (p.H i) (p.f i)) := by
  obtain ⟨A,he,hf⟩ := q.trials
  obtain ⟨_,hs⟩ := q.start hL hγ
  obtain ⟨_,hw⟩ := hs.wave hv hd hl hu
  have hc₁ := q.tests.1 p.χ₁ (by simp)
  have hc₂ := q.tests.1 p.χ₂ (by simp)
  constructor
  · apply test_bound hd hs.down (Ψ := p.e)
    rw [funext he]
    exact first_tame A hl hc₁.1 hc₁.2.1 hw
  · apply test_bound hd hs.down (Ψ := p.f)
    rw [funext hf]
    exact second_tame (RankOne.centers hs.down) ⟨d,hd⟩ A hl hc₂.1 hc₂.2.1


end Corner.PulsePrep
