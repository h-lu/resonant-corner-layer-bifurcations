module
public import Resonant.ShapeLimit.Taylor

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

lemma Limit.congr (hf : Limit j f a) (he : ∀ᶠ h in small, f h = g h) : Limit j g a :=
  Tendsto.congr' (he.mono fun _ hh => by rw [hh]) hf

lemma Limit.add (hf : Limit j f a) (hg : Limit j g b) :
    Limit j (fun h => f h + g h) (a+b) := by
  simpa only [Limit,add_div] using Tendsto.add hf hg

lemma Limit.sub (hf : Limit j f a) (hg : Limit j g b) :
    Limit j (fun h => f h - g h) (a-b) := by
  simpa only [Limit,sub_div] using Tendsto.sub hf hg

lemma Limit.mul (hf : Limit j f a) (hg : Tendsto g small (𝓝 b)) :
    Limit j (fun h => f h * g h) (a*b) := by
  simpa only [Limit,div_mul_eq_mul_div] using Tendsto.mul hf hg

lemma Limit.left (hf : Limit j f a) (hg : Tendsto g small (𝓝 b)) :
    Limit j (fun h => g h * f h) (b*a) := by
  simpa only [Limit,mul_div_assoc] using Tendsto.mul hg hf

lemma Limit.left_zero (hf : Limit j f a) (hg : Tendsto g small (𝓝 0)) :
    Limit j (fun h => g h * f h) 0 := by
  simpa only [zero_mul] using hf.left hg

lemma Limit.zero_left (hf : Limit j f 0) (hg : Tendsto g small (𝓝 b)) :
    Limit j (fun h => g h * f h) 0 := by
  simpa only [mul_zero] using hf.left hg

lemma Limit.div (hf : Limit (j+1) f a) : Limit j (fun h => f h/h) a := by
  simpa only [Limit,pow_succ',div_div] using hf

lemma Limit.zero_of_pos (hh : Limit j f a) (hj : 0 < j) : Tendsto f small (𝓝 0) := by
  simpa only [Limit,pow_zero,div_one] using hh.lower hj

lemma Limit.zeros (hh : Limit j f 0) : Tendsto f small (𝓝 0) := by
  cases j with
  | zero => simpa only [Limit,pow_zero,div_one] using hh
  | succ => exact hh.zero_of_pos (Nat.succ_pos _)

lemma Limit.square (hh : Limit j (fun h => f h - g h) a)
    (hg : Tendsto g small (𝓝 b)) (hf : Tendsto f small (𝓝 b)) :
    Limit j (fun h => f h ^ 2 - g h ^ 2) (2*b*a) := by
  rw [two_mul]
  exact (hh.left (hf.add hg)).congr (Eventually.of_forall fun h => by ring)

lemma Limit.same (hh : Limit j (fun h => f h - g h) 0)
    (hg : Tendsto g small (𝓝 b)) : Tendsto f small (𝓝 b) := by
  have h := hh.zeros.add hg
  rw [zero_add] at h
  exact h.congr' (Eventually.of_forall fun h => sub_add_cancel ..)

lemma monomial (j : ℕ) (a : ℝ) : Limit j (fun h => h^j*a) a := by
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with h hp
  have hh : 0 < h := hp
  field_simp

end Corner.ShapeLimit
