module
public import Resonant.ModelTail.Products

@[expose] public noncomputable section
namespace Corner.ModelTail
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}
variable {H₁ H₂ : ι → Wave → ℂ}
variable {δ : ℝ}
open GraphBounds
variable {H₀ : Wave → ℝ} {Z₁ : ι → Wave}


lemma Local.congr (hy : Local R Y) (he : W =ᶠ[R.l] Y) : Local R W := by
  obtain ⟨C,hC,K,hk,hd⟩ := hy.decay
  exact ⟨⟨(hy.rapid.and he).mono (fun _ hi => hi.2.symm ▸ hi.1),
    fun s => grow_congr (hy.growth s) he⟩,C,hC,K,hk,
    (hd.and he).mono (fun _ hi => hi.2.symm ▸ hi.1)⟩

lemma Local.add (hy : Local R Y) (hw : Local R W) : Local R (fun i => Y i + W i) := by
  obtain ⟨C,hC,K,hk,hd⟩ := hy.decay
  obtain ⟨c,hc,B,hb,he⟩ := hw.decay
  refine ⟨hy.toJets.add hw.toJets,max C c,hC.trans_le (le_max_left ..),_,hk.add hb R.scale,?_⟩
  filter_upwards [hd,he,hy.rapid,hw.rapid] with i hi hj ha hh n
  rw [show up n (Y i + W i) = up n (Y i) + up n (W i) by funext z x; simp [up,mul_add],mul_add]
  exact (Trial.wave_add (up_rapid n ha) (up_rapid n hh)).trans
    (add_le_add (hi.mono hC.le (le_max_left ..) le_rfl n) (hj.mono hc.le (le_max_right ..) le_rfl n))

lemma Local.mul (hy : Local R Y) (hx : Cost R false χ) : Local R (fun i => χ i • Y i) := by
  obtain ⟨C,hC,K,hk,hd⟩ := hy.decay
  have ha : Growth R (fun i => ‖χ i‖) := hx
  refine ⟨hy.toJets.mul hx,C,hC,_,ha.mul hk R.scale,?_⟩
  filter_upwards [hd,hy.rapid] with i hi hj n
  rw [show up n (χ i • Y i) = χ i • up n (Y i) by
      funext z x; simp only [up,Pi.smul_apply,smul_eq_mul]; ring,
    Trial.wave_smul (up_rapid n hj),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hi n) (norm_nonneg _)

lemma Local.sub (hy : Local R Y) (hw : Local R W) : Local R (fun i => Y i - W i) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hy.add (hw.mul (Cost.const R (-1:ℂ)))

lemma Local.dominated (hy : Local R Y) (hw : Jets R W)
    (hk : Growth R K) (he : ∀ᶠ i in R.l, ∀ z x, ‖W i z x‖ ≤ K i * ‖Y i z x‖) :
    Local R W := by
  obtain ⟨C,hC,B,hb,hd⟩ := hy.decay
  refine ⟨hw,C,hC,_,hk.mul hb R.scale,?_⟩
  filter_upwards [hy.rapid,hw.rapid,nn hk,he,hd] with i hi hj ht hh ha n
  rw [mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha n) ht)
  apply wave_mono (up_rapid n hj) (up_rapid n hi)
  intro z x
  simp only [up,norm_mul]
  rw [mul_left_comm (K i)]
  exact mul_le_mul_of_nonneg_left (hh z x) (norm_nonneg _)

lemma Local.product (hy : Local R Y) (hw : Jets R W) : Local R (fun i => Y i * W i) := by
  obtain ⟨K,hk,he⟩ := hw.uniform
  refine hy.dominated (hy.toJets.product hw) hk ?_
  filter_upwards [he] with i hi z x
  rw [Pi.mul_apply,Pi.mul_apply,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hi z x) (norm_nonneg _)

lemma Local.symbol (hy : Local R Y) (he : GraphBounds.Symbol R E) :
    Local R (fun i => asWave (E i) * Y i) := by
  obtain ⟨K,hk,hb⟩ := he.2 []
  refine hy.dominated (hy.toJets.symbol he) hk ?_
  filter_upwards [hb] with i hi z x
  simp only [Pi.mul_apply,asWave,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hi (z,x)) (norm_nonneg _)

lemma Local.sum {κ : Type} {F : κ → ι → Wave} (s : Finset κ)
    (hf : ∀ a ∈ s, Local R (F a)) : Local R (fun i => ∑ a ∈ s, F a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Local.zero R
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih (fun b hb => hf b (by simp [hb])))

end Corner.ModelTail
