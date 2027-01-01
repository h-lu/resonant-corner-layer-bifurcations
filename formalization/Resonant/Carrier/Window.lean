module
public import Resonant.Carrier.Source

@[expose] public noncomputable section
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}


def spacingConstant (v : Normal) (M : Cylinder) := M.ρ / Real.sqrt (v.a/2)
def windowBound (v : Normal) (M : Cylinder) (B : ℝ) :=
  max (2 * Real.sqrt (v.a+B) / M.ρ) (4*B)

lemma spacing_pos (hv : Calibrated v) (hm : ModelSmooth M) : 0 < spacingConstant v M := by
  have := hv.a_pos
  have := hm.1
  unfold spacingConstant
  positivity

lemma spacing_lower (hv : Calibrated v) (hm : ModelSmooth M) (hh : 0 < h)
    (hp : Real.sqrt (v.a/2) ≤ meridianK M h n) :
    1 ≤ spacingConstant v M * h * |2*(n:ℝ)| := by
  have := hv.a_pos
  have := hm.1
  rw [spacingConstant,abs_of_nonneg (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity),one_mul]
  exact hp.trans (by rw [meridianK]; nlinarith [show 0 ≤ h*M.ρ*n by positivity])

lemma align (hm : ModelSmooth M) (hh : 0 < h) (hh' : h ≤ 1)
    (he : |(meridianK M h n)^2 - v.a| ≤ B*h) :
    Aligned v M h 4 (2*n) (windowBound v M B) := by
  have hhB := (abs_nonneg _).trans he
  have hb := nonneg_of_mul_nonneg_left hhB hh
  have hk : meridianK M h n ≤ Real.sqrt (v.a+B) := by
    apply Real.le_sqrt_of_sq_le
    linarith [(abs_le.mp he).2,mul_le_of_le_one_right hb hh']
  refine ⟨hh,hh',le_trans ?_ (le_max_left ..),?_⟩
  · rw [abs_of_nonneg (by positivity),le_div_iff₀ hm.1]
    rw [meridianK] at hk
    linarith only [hk]
  rw [show (h*M.ρ*(2*n))^2 - 4*v.a = 4*((meridianK M h n)^2 - v.a) by
    unfold meridianK; ring,abs_mul,abs_of_pos (show (0:ℝ) < 4 by norm_num)]
  exact (mul_le_mul_of_nonneg_left he (by norm_num)).trans
    ((mul_assoc ..).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_right ..) hh.le))

structure Entry (v : Normal) (M : Cylinder) (B C h : ℝ) (n : ℕ) (ξ : Wave) (U : Line) : Prop where
  aligned : Aligned v M h 4 (2*n) B
  locked : Locked v M (meridianK M h n) U
  rapid : rapidWave ξ
  norm : waveNorm ξ = 1
  small : WaveError (demodulate n ξ - LeadingWave v U) 0 0 (C*h)

lemma reduce_error (hv : Calibrated v) (hh : 0 < h) (hC : 0 < C)
    (hp : Real.sqrt (v.a/2) ≤ meridianK M h n)
    (he : WaveError w 0 0 (C*(h/meridianK M h n))) :
    WaveError w 0 0 ((C/Real.sqrt (v.a/2))*h) := by
  have := hv.a_pos
  intro z x
  refine (he z x).trans ?_
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) le_rfl (by positivity) hp



theorem window (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ) :
    ∃ B, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n, (∀ s, |L h n 0 s| ≤ margin v M*h) →
      ∃ U, Entry v M B C h n (ψ h n 0) U := by
  obtain ⟨c,hc,D,hD,ε,hε,P,_,hp,_,_,_,_,hE⟩ := hw.2.2
  obtain ⟨C,hC,hb⟩ := hE 0 0 0
  have := hv.a_pos
  have ha := margin_pos hv.a_pos hm
  refine ⟨windowBound v M (margin v M+Centers.drift v M D),C/Real.sqrt (v.a/2),by positivity,?_⟩
  filter_upwards [active hc hε ha,momentum hv.a_pos hm hw ha,hb] with h hh hk hu n hn
  have he : NearEnergy v M L c h n 0 := zero_near ((hn false).trans hh.2.2)
  obtain ⟨hl,hs⟩ := hp h hh.1
  obtain ⟨hlo,hhi⟩ := hk n false (hn false)
  have ht := hs n 0 he hhi
  have hd := Centers.error hl hD ⟨hh.1.1,hh.2.1⟩ he false
  rw [energy_eq,Nat.cast_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at hd
  refine ⟨P h n 0,align hm hh.1.1 hh.2.1 ?_,locked hlo ht,ht.1.1,
    by rw [waveNorm,ht.1.2.1,Complex.one_re,Real.sqrt_one],
    reduce_error hv hh.1.1 hC hlo ?_⟩
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp hd,abs_le.mp (hn false)]
  simpa using hu n 0 he hhi


end Corner.Carrier
