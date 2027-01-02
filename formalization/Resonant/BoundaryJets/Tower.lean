module
public import Resonant.BoundaryJets.Regular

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

def Jet (B : ℕ → Data N) (b : Bool) (Y : ℕ → Field N) : ℕ → Prop
  | 0 => Reg B Y ∧ Control B b Y
  | k+1 => Reg B Y ∧ Control B b Y ∧ ∀ j, Jet B b (step Y j) k

namespace Jet

lemma reg (h : Jet B b Y k) : Reg B Y := by cases k <;> exact h.1
lemma value (h : Jet B b Y k) : Control B b Y := by
  cases k
  · exact h.2
  exact h.2.1

lemma diff (h : Jet B b Y (k+1)) (j : Fin N) : Jet B b (step Y j) k := h.2.2 j

lemma down (h : Jet B b Y (k+1)) : Jet B b Y k := by
  induction k generalizing Y with
  | zero => exact ⟨h.reg,h.value⟩
  | succ k ih => exact ⟨h.reg,h.value,fun j => ih (h.diff j)⟩

lemma mono (h : Jet B b Y k) (hl : l ≤ k) : Jet B b Y l := by
  induction hl with
  | refl => exact h
  | step _ ih => exact ih h.down

lemma weaken (h : Jet B b Y k) : Jet B false Y k := by
  induction k generalizing Y with
  | zero => exact ⟨h.reg,h.value.weaken⟩
  | succ k ih => exact ⟨h.reg,h.value.weaken,fun j => ih (h.diff j)⟩

lemma replace (h : Jet B b Y k) (hb : Valid B) (hW : Reg B W) (he : SameOn B W Y) :
    Jet B b W k := by
  have hv : Control B b W := h.value.le (Eventually.of_forall fun i x hx =>
    (congrArg abs (he i x hx)).le)
  induction k generalizing Y W with
  | zero => exact ⟨hW,hv⟩
  | succ k ih =>
    refine ⟨hW,hv,fun j => ?_⟩
    have ht := he.step hb hW h.reg j
    exact ih (h.diff j) (hW.step j) ht ((h.diff j).value.le
      (Eventually.of_forall fun i x hx => (congrArg abs (ht i x hx)).le))

lemma zero (B : ℕ → Data N) (b : Bool) (k : ℕ) : Jet B b 0 k := by
  induction k with
  | zero => exact ⟨Reg.zero _,Control.zero ..⟩
  | succ k ih =>
    refine ⟨Reg.zero _,Control.zero ..,fun j => ?_⟩
    rw [show step (0 : ℕ → Field N) j = 0 by ext i x; simp [step,Away.dir,D]]
    exact ih

lemma constant (B : ℕ → Data N) (c : ℝ) (k : ℕ) : Jet B false (fun _ _ => c) k := by
  cases k with
  | zero => exact ⟨Reg.constant B c,Control.constant B c⟩
  | succ k =>
    refine ⟨Reg.constant B c,Control.constant B c,fun j => ?_⟩
    rw [show step (fun _ _ => c) j = 0 by ext i x; simp [step,Away.dir,D]]
    exact zero ..

lemma add (h : Jet B b Y k) (hb : Valid B) (g : Jet B b W k) : Jet B b (Y+W) k := by
  induction k generalizing Y W with
  | zero => exact ⟨h.reg.add g.reg,h.value.add g.value⟩
  | succ k ih =>
    refine ⟨h.reg.add g.reg,h.value.add g.value,fun j => ?_⟩
    exact (ih (h.diff j) (g.diff j)).replace hb ((h.reg.add g.reg).step j) (step_add h.reg g.reg j)

lemma sum {ι : Type} (s : Finset ι) {F : ι → ℕ → Field N} (hb : Valid B)
    (h : ∀ j ∈ s, Jet B b (F j) k) : Jet B b (∑ j ∈ s, F j) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero B b k
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (by simp)).add hb (ih fun j hj => h _ (by simp [hj]))

lemma mul (h : Jet B b Y k) (hb : Valid B) (g : Jet B false W k) : Jet B b (Y*W) k := by
  induction k generalizing Y W with
  | zero => exact ⟨h.reg.mul g.reg,h.value.mul g.value⟩
  | succ k ih =>
    refine ⟨h.reg.mul g.reg,h.value.mul g.value,fun j => ?_⟩
    exact ((ih (h.diff j) g.down).add hb (ih h.down (g.diff j))).replace hb
      ((h.reg.mul g.reg).step j) (step_mul h.reg g.reg j)

lemma left (h : Jet B b Y k) (hb : Valid B) (g : Jet B false W k) : Jet B b (W*Y) k :=
  mul_comm Y W ▸ h.mul hb g

end Jet

end Corner.BoundaryJets
