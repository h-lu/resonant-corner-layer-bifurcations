module
public import Resonant.ShapeTrace.Read

@[expose] public noncomputable section
namespace Corner.ShapeLimit
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside
variable {N j k i l : ℕ} {d : Data N} {v : Normal} {D : Set (E N)}
    {u w f g q p : Line} {x y e : E N} {U V : Family N} {A : Coeff N} {γ : ℝ → E N}
    {a b s t h r C : ℝ}
open ShapeTrace Asymptotics

abbrev small := 𝓝[>] (0:ℝ)
lemma down : Tendsto (fun h : ℝ => h) small (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

def Limit (j : ℕ) (f : Line) (a : ℝ) := Tendsto (fun h => f h / h^j) small (𝓝 a)

def poly (f : Line) (j : ℕ) (h : ℝ) :=
  ∑ i ∈ Finset.range (j+1), h^i * iteratedDeriv i f 0 / i.factorial

lemma taylor (hf : ContDiffAt ℝ ∞ f 0) (j : ℕ) :
    Limit j (fun h => f h - poly f j h) 0 := by
  obtain ⟨U,hu,hf'⟩ := hf.contDiffOn (show (j:ℕ∞ω) ≤ ∞ by simp) (by simp)
  obtain ⟨δ,hd,hs⟩ := Metric.mem_nhds_iff.mp hu
  have hh := taylor_isLittleO (convex_ball (0:ℝ) δ) (mem_ball_self hd) (hf'.mono hs)
  rw [nhdsWithin_eq_nhds.mpr (ball_mem_nhds _ hd)] at hh
  refine (hh.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards with h
  simp only [taylor_within_apply,sub_zero,poly,smul_eq_mul,
    iteratedDerivWithin_of_isOpen isOpen_ball (mem_ball_self hd)]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma Limit.lower (hh : Limit j f a) (hi : i < j) : Limit i f 0 := by
  have h := Tendsto.mul hh (down.pow (j-i))
  rw [zero_pow (by omega : j-i ≠ 0),mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [pow_sub₀ _ hp.ne' hi.le]
  field_simp

lemma Limit.derivative (hh : Limit j f a) (hf : ContDiffAt ℝ ∞ f 0) :
    iteratedDeriv j f 0 = j.factorial * a := by
  induction j using Nat.strong_induction_on generalizing a with
  | ind j ih =>
    have hc : ∀ i < j, iteratedDeriv i f 0 = 0 :=
      fun i hi => by rw [ih i hi (hh.lower hi),mul_zero]
    have he (h : ℝ) : poly f j h = h^j * iteratedDeriv j f 0 / j.factorial := by
      rw [poly,Finset.sum_range_succ]
      have hz : ∀ i ∈ Finset.range j, h^i*iteratedDeriv i f 0 / i.factorial = 0 := by
        intro i hi
        rw [hc i (Finset.mem_range.mp hi),mul_zero,zero_div]
      rw [Finset.sum_eq_zero hz,zero_add]
    have ha := Tendsto.sub hh (taylor hf j)
    rw [sub_zero] at ha
    have ht : Tendsto (fun _ : ℝ => iteratedDeriv j f 0 / j.factorial) small (𝓝 a) := by
      refine ha.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hp : 0 < t := ht
      rw [← sub_div,sub_sub_cancel,he]
      field_simp
    have hr := tendsto_nhds_unique tendsto_const_nhds ht
    rw [← hr]
    field_simp

end Corner.ShapeLimit
