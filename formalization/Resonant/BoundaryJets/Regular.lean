module
public import Resonant.BoundaryJets.Control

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

def Reg (B : ℕ → Data N) (Y : ℕ → Field N) := ∀ i, Smooth (B i).closed (Y i)
def Valid (B : ℕ → Data N) := ∀ i, Geometry (B i)
def SameOn (B : ℕ → Data N) (Y W : ℕ → Field N) :=
  ∀ i, ∀ x ∈ (B i).closed, Y i x = W i x

def step (Y : ℕ → Field N) (j : Fin N) := fun i => Away.dir (Y i) j
def delta (Y : ℕ → Field N) := fun i => Lap (Y i)

namespace Reg
lemma zero (B : ℕ → Data N) : Reg B 0 := fun _ _ _ => contDiffAt_const

lemma add (h : Reg B Y) (g : Reg B W) : Reg B (Y+W) :=
  fun i _ hx => (h i _ hx).add (g i _ hx)

lemma mul (h : Reg B Y) (g : Reg B W) : Reg B (Y*W) :=
  fun i _ hx => (h i _ hx).mul (g i _ hx)

lemma constant (B : ℕ → Data N) (c : ℝ) : Reg B (fun _ _ => c) :=
  fun _ _ _ => contDiffAt_const

lemma sum {ι : Type} (s : Finset ι) {F : ι → ℕ → Field N} (h : ∀ j ∈ s, Reg B (F j)) :
    Reg B (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero B
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih fun j hj => h _ (by simp [hj]))

lemma step (h : Reg B Y) (j : Fin N) : Reg B (step Y j) := fun i => Away.dir_smooth (h i) j

lemma delta (h : Reg B Y) : Reg B (delta Y) := fun i _ hx => Zoom.lap_inf (h i _ hx)

lemma comp (H : System M F Φ) (j : Fin N) : Reg B (component F j) :=
  fun i => H.component_smooth i j

end Reg

lemma SameOn.step (h : SameOn B Y W) (hb : Valid B) (h₁ : Reg B Y) (h₂ : Reg B W)
    (j : Fin N) : SameOn B (step Y j) (step W j) := by
  intro i x hx
  exact DFunLike.congr_fun (Coast.derivative (hb i) hx (h₁ i _ hx) (h₂ i _ hx)
    (fun _ hi => h i _ (subset_closure hi))) (standard j)

lemma step_add (h₁ : Reg B Y) (h₂ : Reg B W) (j : Fin N) :
    SameOn B (step (Y+W) j) (step Y j + step W j) := by
  intro i x hx
  change fderiv ℝ (Y i + W i) x (standard j) = _
  rw [fderiv_add ((h₁ i x hx).differentiableAt (by simp)) ((h₂ i x hx).differentiableAt (by simp))]
  rfl

lemma step_mul (h₁ : Reg B Y) (h₂ : Reg B W) (j : Fin N) :
    SameOn B (step (Y*W) j) (step Y j * W + Y * step W j) :=
  fun i x hx => Locality.mul_dir ((h₁ i _ hx).differentiableAt (by simp))
    ((h₂ i _ hx).differentiableAt (by simp)) j

lemma step_delta (h : Reg B Y) (j : Fin N) :
    SameOn B (delta (step Y j)) (step (delta Y) j) :=
  fun i _ hx => Zoom.lap_D (h i _ hx) _

end Corner.BoundaryJets
