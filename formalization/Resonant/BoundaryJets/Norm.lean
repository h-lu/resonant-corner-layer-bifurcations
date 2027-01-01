module
public import Resonant.BoundaryJets.Tower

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

def magnitude (Y : ℕ → Field N) (k : ℕ) := fun i x => ‖iteratedFDeriv ℝ k (Y i) x‖

lemma value_norm (h : Control B b Y) : Control B b (magnitude Y 0) :=
  h.le (Eventually.of_forall fun i x _ => by simp [magnitude])

lemma of_value_norm (h : Control B b (magnitude Y 0)) : Control B b Y :=
  h.le (Eventually.of_forall fun i x _ => by simp [magnitude])

lemma next (h : Reg B Y) (hg : Control B b (magnitude Y (k+1))) (j : Fin N) :
    Control B b (magnitude (step Y j) k) := by
  let L := (ContinuousLinearMap.apply ℝ ℝ (standard j) : (E N →L[ℝ] ℝ) →L[ℝ] ℝ)
  refine (hg.mul (Control.constant B ‖L‖)).le (Eventually.of_forall fun i x hx => ?_)
  simp only [Pi.mul_apply,magnitude,abs_norm,abs_mul]
  rw [abs_of_nonneg (norm_nonneg L),mul_comm]
  exact Away.dir_norm (h i x hx) k j

lemma combined (h : Reg B Y)
    (hg : ∀ j, Control B b (magnitude (step Y j) k)) :
    Control B b (magnitude Y (k+1)) := by
  refine (Control.sum Finset.univ (F := fun j => magnitude (step Y j) k)
    (fun j _ => hg j)).le (Eventually.of_forall fun i x hx => ?_)
  simp only [Finset.sum_apply,magnitude,abs_norm]
  exact (Away.full_norm (h i x hx) k).trans (le_abs_self _)

lemma Jet.norm (h : Jet B b Y k) : Control B b (magnitude Y k) := by
  induction k generalizing Y with
  | zero => exact value_norm h.value
  | succ k ih => exact combined h.reg (fun j => ih (h.diff j))

lemma Jet.of_norm (h : Reg B Y) (hg : ∀ j ≤ k, Control B b (magnitude Y j)) :
    Jet B b Y k := by
  induction k generalizing Y with
  | zero => exact ⟨h,of_value_norm (hg _ le_rfl)⟩
  | succ k ih => exact ⟨h,of_value_norm (hg _ (Nat.zero_le _)),fun j =>
      ih (h.step j) fun m hm => next h (hg (m+1) (by omega)) j⟩

lemma Jet.component (H : System M F Φ) (j : Fin N) (k : ℕ) :
    Jet B false (Coast.component F j) k := by
  refine of_norm (Reg.comp H j) fun m _ => ?_
  obtain ⟨C,hC,h⟩ := H.bounds j m
  exact ⟨C,hC,h.mono fun _ hi x hx => by simpa only [magnitude,abs_norm] using hi x hx⟩

lemma Control.grad {B : ℕ → Data N} {Y : ℕ → Field N} (h : Control B b (magnitude Y 1)) :
    Control B b (fun i x => ‖fderiv ℝ (Y i) x‖) :=
  h.le (Eventually.of_forall fun i x _ => by simp only [magnitude,norm_iteratedFDeriv_one,le_refl])

lemma Control.hess (h : Control B b (magnitude Y 2)) :
    Control B b (fun i x => ‖fderiv ℝ (fderiv ℝ (Y i)) x‖) :=
  h.le (Eventually.of_forall fun i x _ => by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact le_rfl)

end Corner.BoundaryJets
