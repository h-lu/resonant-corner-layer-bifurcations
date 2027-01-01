module
public import Resonant.PairBranches.Scalar

@[expose] public noncomputable section
namespace Corner.PairBranches
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open Away Isolate
variable {ι κ : Type} {R : Regime ι} {S : Regime κ} {f g q : ι → ℝ}
  {v₀ : ι → E k} {b₀ : Bool} {i₀ : κ → ι}
open SlowScale PairRegime
variable {u : ι → Item} {z : Item}
variable {ξ η : E 4} {X Y : ι → E 4} {v : Item}
open PairLocation

def Vanish (R : Regime ι) (u : ι → Item) (f g : ι → ℝ) :=
  Cost R true (fun i => eqn (u i) (f i) (g i))

lemma alternative (h : Parts R u f g) : Cost R true f ∨ Vanish R u f g :=
  (product h.dec h.left).symm

lemma single (h : Parts R u f g) (hf : Vanish R u f g) (hg : Cost R true g) :
    (∀ᶠ i in R.l, (u i).t < 0) ∧ Cost R true (fun i => f i - (u i).axis) := by
  have he : Cost R true (fun i => 2*(u i).speed + (u i).B*f i^2) := by
    have hp := (hg.mul h.second).mul_left h.family.C.cost
    unfold Vanish at hf
    refine (hf.sub hp).congr (Eventually.of_forall fun i => ?_)
    unfold eqn
    ring
  have hh := radial (g := fun i => (u i).axis) h.family he h.family.Bi.cost (by
    filter_upwards [h.family.valid,h.nonneg] with i hi hx
    exact ⟨hi.first.ne',hx.1,hi.axis_pos.le,by rw [abs_of_pos hi.first,hi.axis_sq]⟩)
  refine ⟨?_,hh.2⟩
  filter_upwards [hh.1,h.family.valid] with i hi hv
  exact neg_of_mul_neg_left hi hv.first.le

lemma diff (h : Parts R u f g) (hf : Vanish R u f g) (hg : Vanish R u g f) :
    Cost R true (fun i => f i^2 - g i^2) := by
  apply cancel _ h.family.minus.cost (h.family.valid.mono fun _ hi => hi.minus)
  unfold Vanish at hf hg
  refine (hf.sub hg).congr (Eventually.of_forall fun i => ?_)
  unfold eqn
  ring

lemma both (h : Parts R u f g) (hf : Vanish R u f g) (hg : Vanish R u g f) :
    (∀ᶠ i in R.l, (u i).t*((u i).B+(u i).C) < 0) ∧
      Cost R true (fun i => f i - (u i).mixed) := by
  have hd := (diff h hf hg).mul_left h.family.C.cost
  have he : Cost R true (fun i => 2*(u i).speed + ((u i).B+(u i).C)*f i^2) := by
    unfold Vanish at hf
    refine (hf.add hd).congr (Eventually.of_forall fun i => ?_)
    unfold eqn
    ring
  apply radial h.family he h.family.plus.cost
  filter_upwards [h.family.valid,h.nonneg] with i hi hx
  exact ⟨hi.plus,hx.1,hi.mixed_pos.le,hi.mixed_sq⟩

end Corner.PairBranches
