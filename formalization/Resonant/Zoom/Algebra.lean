module
public import Resonant.Zoom.Bounds

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A B P Q : ι → Field N}



lemma FiniteBounds.add (h : FiniteBounds l A n) (k : FiniteBounds l B n)
    (ha : Local l A) (hb : Local l B) : FiniteBounds l (A+B) n := by
  induction n generalizing A B with
  | zero => exact h.base.add k.base
  | succ _ ih =>
    refine ⟨h.base.add k.base,fun v => (ih (h.2 v) (k.2 v) (ha.diff v) (hb.diff v)).congr ?_⟩
    intro R
    filter_upwards [ha R,hb R] with i hi hj x hx
    simp only [diff,D,Pi.add_apply,fderiv_add ((hi x hx).differentiableAt (by simp))
      ((hj x hx).differentiableAt (by simp)),add_apply]

lemma FiniteBounds.sub (h : FiniteBounds l A n) (k : FiniteBounds l B n)
    (ha : Local l A) (hb : Local l B) : FiniteBounds l (A-B) n := by
  induction n generalizing A B with
  | zero => exact h.base.sub k.base
  | succ _ ih =>
    refine ⟨h.base.sub k.base,fun v => (ih (h.2 v) (k.2 v) (ha.diff v) (hb.diff v)).congr ?_⟩
    intro R
    filter_upwards [ha R,hb R] with i hi hj x hx
    simp only [diff,D,Pi.sub_apply,fderiv_sub ((hi x hx).differentiableAt (by simp))
      ((hj x hx).differentiableAt (by simp)),sub_apply]

lemma FiniteBounds.down (h : FiniteBounds l A (n+1)) : FiniteBounds l A n := by
  induction n generalizing A with
  | zero => exact h.base
  | succ n ih => exact ⟨h.base,fun v => ih (h.2 v)⟩

lemma d_product (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E N) :
    D (f*g) v x = f x * D g v x + D f v x * g x := by
  rw [D,fderiv_mul hf hg]
  simp [D,mul_comm]

lemma FiniteBounds.mul (h : FiniteBounds l A n) (k : FiniteBounds l B n)
    (ha : Local l A) (hb : Local l B) : FiniteBounds l (A*B) n := by
  induction n generalizing A B with
  | zero => exact h.base.mul k.base
  | succ _ ih =>
    refine ⟨h.base.mul k.base,fun v => ?_⟩
    refine ((ih h.down (k.2 v) ha (hb.diff v)).add (ih (h.2 v) k.down (ha.diff v) hb)
      (ha.mul (hb.diff v)) ((ha.diff v).mul hb)).congr ?_
    intro R
    filter_upwards [ha R,hb R] with i hi hj x hx
    exact (d_product ((hi x hx).differentiableAt (by simp))
      ((hj x hx).differentiableAt (by simp)) v).symm

lemma BoundedJets.add (h : BoundedJets l A) (k : BoundedJets l B) : BoundedJets l (A+B) :=
  ⟨h.1.add k.1, fun n => (h.2 n).add (k.2 n) h.1 k.1⟩
lemma BoundedJets.sub (h : BoundedJets l A) (k : BoundedJets l B) : BoundedJets l (A-B) :=
  ⟨h.1.sub k.1, fun n => (h.2 n).sub (k.2 n) h.1 k.1⟩
lemma BoundedJets.mul (h : BoundedJets l A) (k : BoundedJets l B) : BoundedJets l (A*B) :=
  ⟨h.1.mul k.1, fun n => (h.2 n).mul (k.2 n) h.1 k.1⟩

lemma FiniteBounds.const {a : ι → ℝ} (h : ∃ C, ∀ᶠ i in l, |a i| ≤ C) (n : ℕ) :
    FiniteBounds l (fun i (_ : E N) => a i) n := by
  have h0 : Bdd l (fun i (_ : E N) => a i) := by
    obtain ⟨C,hC⟩ := h
    exact fun R => ⟨|C|+1,by positivity,hC.mono fun i hi _ _ =>
      hi.trans (by linarith [le_abs_self C])⟩
  induction n generalizing a with
  | zero => exact h0
  | succ _ ih =>
    refine ⟨h0,fun v => ?_⟩
    have hz : Bdd l (fun _ (_ : E N) => 0) :=
      fun _ => ⟨1,one_pos,Eventually.of_forall fun _ _ _ => by norm_num⟩
    refine (ih (a := fun _ => 0) ⟨0,Eventually.of_forall fun _ => by simp⟩ hz).congr ?_
    exact fun _ => Eventually.of_forall fun i x _ => by simp [Zoom.diff,D]

lemma BoundedJets.const {a : ι → ℝ} (h : ∃ C, ∀ᶠ i in l, |a i| ≤ C) :
    BoundedJets l (fun i (_ : E N) => a i) :=
  ⟨fun _ => Eventually.of_forall fun _ _ _ => contDiffAt_const,FiniteBounds.const h⟩

lemma BoundedJets.fixed (a : ℝ) : BoundedJets l (fun _ (_ : E N) => a) :=
  .const ⟨|a|,Eventually.of_forall fun _ => le_rfl⟩

end Corner.Zoom

