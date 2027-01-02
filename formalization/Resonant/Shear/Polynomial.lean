module
public import Resonant.Shear.Divide

@[expose] public noncomputable section
namespace Corner.Shear
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point}


def wt (q : Point) := 1 + |q.p.1|

def Poly (u : Point → ℝ) := ∃ n : ℕ, u =O[Band.limit] fun q => wt q ^ n

lemma norm_weight (q : Point) (n : ℕ) : ‖wt q ^ n‖ = wt q ^ n := by
  unfold wt
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]

lemma Poly.bdd (h : u =O[Band.limit] fun _ => (1:ℝ)) : Poly u :=
  ⟨0,by simpa only [pow_zero]⟩

lemma Poly.const (a : ℝ) : Poly (fun _ => a) :=
  Poly.bdd (isBigO_const_one ℝ a Band.limit)

lemma Poly.time : Poly Point.h :=
  Poly.bdd (Band.he.trans (et.trans t1))

lemma Poly.space : Poly (fun q => q.p.1) := by
  refine ⟨1,isBigO_of_le _ fun q => ?_⟩
  rw [norm_weight,pow_one,Real.norm_eq_abs]
  exact le_add_of_nonneg_left zero_le_one

lemma Poly.mono (hu : u =O[Band.limit] fun q => wt q ^ n) (hn : n ≤ m) :
    u =O[Band.limit] fun q => wt q ^ m := by
  refine hu.trans (isBigO_of_le _ fun q => ?_)
  rw [norm_weight,norm_weight]
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) hn

lemma Poly.add (hu : Poly u) (hw : Poly w) : Poly (fun q => u q + w q) := by
  obtain ⟨n,hn⟩ := hu
  obtain ⟨m,hm⟩ := hw
  exact ⟨n+m,(Poly.mono hn (Nat.le_add_right ..)).add (Poly.mono hm (Nat.le_add_left ..))⟩

lemma Poly.mul (hu : Poly u) (hw : Poly w) : Poly (fun q => u q * w q) := by
  obtain ⟨n,hn⟩ := hu
  obtain ⟨m,hm⟩ := hw
  exact ⟨n+m,(hn.mul hm).congr_right fun q => (pow_add ..).symm⟩

lemma Poly.neg (hu : Poly u) : Poly (fun q => -u q) := by
  simpa only [neg_one_mul] using (Poly.const (-1)).mul hu

lemma Poly.sub (hu : Poly u) (hw : Poly w) : Poly (fun q => u q - w q) := by
  simpa only [sub_eq_add_neg] using hu.add hw.neg

lemma Poly.pow (hu : Poly u) (n : ℕ) : Poly (fun q => u q ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (Poly.const 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hu

lemma Poly.core (hf : Envelope.Smooth f) : Poly (fun q => f q.p.2) := by
  obtain ⟨C,hC⟩ := (hf.2.compact_of_continuous Meridian.positive.ne' hf.1.continuous).exists_bound_of_continuousOn continuousOn_id
  apply Poly.bdd
  apply IsBigO.of_bound C
  filter_upwards with q
  rw [norm_one,mul_one]
  exact hC _ (mem_range_self _)

lemma Poly.shift (hf : Band.Smooth F) : Poly (fun q => F (Band.loc q)) := Poly.bdd hf.bounded


end Corner.Shear
