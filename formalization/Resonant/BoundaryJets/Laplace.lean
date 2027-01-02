module
public import Resonant.BoundaryJets.Norm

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

lemma sum_delta {ι : Type} (s : Finset ι) {G : ι → ℕ → Field N} (h : ∀ j ∈ s, Reg B (G j)) :
    SameOn B (delta (∑ j ∈ s, G j)) (∑ j ∈ s, delta (G j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro i x _
    simp [delta,Lap,show (0 : Field N) = fun _ => 0 from rfl,InnerProductSpace.laplacian_const]
  | @insert j s hj ih =>
    have hs := fun a (ha : a ∈ s) => h a (Finset.mem_insert_of_mem ha)
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    intro i x hx
    have ht := h j (Finset.mem_insert_self ..)
    have he : Lap (G j i + (∑ a ∈ s, G a) i) x = Lap (G j i) x + Lap ((∑ a ∈ s, G a) i) x :=
      ((ht i _ hx).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).laplacian_add ((Reg.sum s hs i _ hx).of_le (by simp))
    exact he.trans (congrArg (Lap (G j i) x + ·) (ih hs i x hx))

namespace Jet
lemma lap (h : Jet B b Y (k+2)) (hb : Valid B) : Jet B b (delta Y) k := by
  have hh := sum Finset.univ (F := fun j => step (step Y j) j) hb (fun j _ => (h.diff j).diff j)
  refine hh.replace hb h.reg.delta ?_
  intro i x hx
  simp only [Finset.sum_apply]
  exact lap_d ((h.reg i x hx).of_le (by simp))

lemma lap_sum {ι : Type} (s : Finset ι) {G : ι → ℕ → Field N}
    (hb : Valid B) (hr : ∀ j ∈ s, Reg B (G j))
    (h : ∀ j ∈ s, Jet B b (delta (G j)) k) : Jet B b (delta (∑ j ∈ s, G j)) k :=
  (sum s hb h).replace hb (Reg.sum s hr).delta (sum_delta s hr)

lemma lap_product (h : Jet B b Y (k+1)) (hb : Valid B) (hl : Jet B b (delta Y) k)
    (g : Jet B false W (k+2)) : Jet B b (delta (W*Y)) k := by
  have hm := (h.down.left hb (g.lap hb)).add hb (hl.left hb g.down.down)
  have hg := sum Finset.univ (F := fun j => (fun _ _ => (2:ℝ)) * step W j * step Y j)
    hb (fun j _ => (h.diff j).left hb ((constant B 2 k).mul hb ((g.diff j).down)))
  refine (hm.add hb hg).replace hb (g.reg.mul h.reg).delta ?_
  intro i x hx
  simp only [Finset.sum_apply,Pi.add_apply,Pi.mul_apply]
  exact Up.lap_product ((g.reg i x hx).of_le (by simp)) ((h.reg i x hx).of_le (by simp))

end Jet

end Corner.BoundaryJets
