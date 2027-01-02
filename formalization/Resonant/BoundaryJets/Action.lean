module
public import Resonant.BoundaryJets.Laplace

@[expose] public noncomputable section
namespace Corner.BoundaryJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}
open Coast Mobile
variable {B : ℕ → Data N} {P Q F : ℕ → E N → E N} {Φ : E N → E N}
  {X : ℕ → E N} {Y W Z : ℕ → Field N} {b : Bool} {m l : ℕ}
  {M : Motion atTop B d P Q}

def acting (F : ℕ → E N → E N) (Y : ℕ → Field N) := fun i => act (F i) (Y i)

lemma expand (F : ℕ → E N → E N) (Y : ℕ → Field N) :
    acting F Y = ∑ j, component F j * step Y j := by
  ext i x
  simp only [acting,act_components,Finset.sum_apply,Pi.mul_apply]
  rfl

lemma Reg.action (h : Reg B Y) (H : System M F Φ) : Reg B (acting F Y) := by
  rw [expand]
  exact Reg.sum _ fun j _ => (Reg.comp H j).mul (h.step j)

lemma step_action (h : Reg B Y) (H : System M F Φ) (j : Fin N) :
    SameOn B (step (acting F Y) j)
      (acting F (step Y j) + ∑ l, step (component F l) j * step Y l) := by
  intro i x hx
  simp only [step,Away.dir,acting,Finset.sum_apply,Pi.add_apply,Pi.mul_apply]
  have hf := (H.good i).smooth x hx
  have hg : ContDiffAt ℝ 2 (Y i) x := (h i x hx).of_le (by simp)
  have he (l : Fin N) : D (component F l i) (standard j) x =
      (fderiv ℝ (F i) x (standard j)) l := by
    let L := (EuclideanSpace.proj l : E N →L[ℝ] ℝ)
    change fderiv ℝ (L ∘ F i) x (standard j) = _
    rw [fderiv_comp x L.differentiableAt (hf.differentiableAt (by simp)),L.fderiv]
    rfl
  have hh := d_act hg (hf.differentiableAt (by simp)) (standard j)
  rw [show fderiv ℝ (Y i) x (fderiv ℝ (F i) x (standard j)) =
      ∑ l, (fderiv ℝ (F i) x (standard j)) l * D (Y i) (standard l) x from
      congrFun (act_components (fun _ => fderiv ℝ (F i) x (standard j)) (Y i)) x] at hh
  simp_rw [he]
  change _ = D (D (Y i) (standard j)) (F i x) x + _
  rw [show D (D (Y i) (standard j)) (F i x) x = _ from
    D_deriv hg (standard j) (F i x),Hess_symm hg (F i x) (standard j)]
  exact hh.trans (add_comm ..)

namespace Jet
lemma action (h : Jet B b Y (k+1)) (H : System M F Φ) : Jet B b (acting F Y) k := by
  rw [expand]
  exact sum _ M.valid (fun j _ => (h.diff j).left M.valid (component H _ _))

lemma lap_action (h : Jet B b Y (k+2)) (hl : Jet B b (delta Y) (k+1)) (H : System M F Φ) :
    Jet B b (delta (acting F Y)) k := by
  rw [expand]
  refine lap_sum _ M.valid (fun j _ => (Reg.comp H j).mul (h.reg.step j)) (fun j _ => ?_)
  have hh := (hl.diff j).replace M.valid (h.reg.step j).delta (step_delta h.reg j)
  exact (h.diff j).lap_product M.valid hh (component H _ _)

lemma commute (h : Jet B b Y (k+1)) (H : System M F Φ)
    (ha : Jet B b (acting F Y) (k+1)) (j : Fin N) :
    Jet B b (acting F (step Y j)) k := by
  have hg := sum Finset.univ (F := fun l => step (Coast.component F l) j * step Y l) M.valid
    (fun l _ => (h.diff l).left M.valid ((component H l (k+1)).diff j))
  refine ((ha.diff j).add M.valid (hg.left M.valid (constant B (-1) k))).replace M.valid
    ((h.reg.step j).action H) ?_
  intro i x hx
  rw [Pi.add_apply,Pi.add_apply,step_action h.reg H j i x hx,Pi.add_apply,Pi.add_apply,
    Pi.mul_apply,Pi.mul_apply]
  ring
end Jet

end Corner.BoundaryJets
