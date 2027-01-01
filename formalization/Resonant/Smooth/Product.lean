module
public import Resonant.Smooth.Differentiate
public import Resonant.Smooth.Unique

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


lemma lap_d (hf : ContDiffAt ℝ 2 f x) :
    Lap f x = ∑ i, D (D f (standard i)) (standard i) x := UC.lap hf

lemma lap_product (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Lap (fun y => f y * g y) x = Lap f x * g x + f x * Lap g x +
      ∑ i : Fin N, 2 * D f (standard i) x * D g (standard i) x := by
  rw [lap_d (hf.mul hg),lap_d hf,lap_d hg,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : D (fun y => f y * g y) (standard i) =ᶠ[𝓝 x]
      fun y => D f (standard i) y * g y + f y * D g (standard i) y := by
    filter_upwards [hf.eventually (by decide),hg.eventually (by decide)] with y hf' hg'
    exact UC.d_mul i (hf'.differentiableAt (by decide)) (hg'.differentiableAt (by decide))
  have h₁ := hf.differentiableAt (by decide)
  have h₂ := hg.differentiableAt (by decide)
  have h₃ := (D_smooth hf (standard i)).differentiableAt (by decide)
  have h₄ := (D_smooth hg (standard i)).differentiableAt (by decide)
  have H : D (D (fun y => f y * g y) (standard i)) (standard i) x =
      D (D f (standard i)*g + f*D g (standard i)) (standard i) x :=
    congrArg (fun L : E N →L[ℝ] ℝ => L (standard i)) (he.fderiv_eq (𝕜 := ℝ))
  rw [H,D,fderiv_add (h₃.mul h₂) (h₁.mul h₄),add_apply,
    (h₃.hasFDerivAt.mul h₂.hasFDerivAt).fderiv,(h₁.hasFDerivAt.mul h₄.hasFDerivAt).fderiv]
  simp [D]
  ring

lemma Bar.product_lap (hd : Geometry d)
    (hf : ∀ y ∈ d.Ω, ContDiffAt ℝ 2 f y) (hg : ∀ y ∈ d.Ω, ContDiffAt ℝ 2 g y)
    (hf' : Bar d (n+1) f) (hg' : Bar d (n+1) g) (hL : Bar d n (Lap f)) (hK : Bar d n (Lap g)) :
    Bar d n (Lap (fun y => f y * g y)) := by
  intro x hx
  refine ((((hL x hx).times (hg'.down x hx) hd.isOpen).plus
    ((hf'.down x hx).times (hK x hx) hd.isOpen) hd.isOpen).plus
      (AtB.sum (s := Finset.univ) (v := fun i y =>
        2 * D f (standard i) y * D g (standard i) y) hd.isOpen fun i _ =>
          ((AtB.const 2).times (hf'.coord i x hx) hd.isOpen).times
            (hg'.coord i x hx) hd.isOpen) hd.isOpen).congr hd.isOpen ?_
  exact Eventually.of_forall fun y hy => lap_product (hf y hy) (hg y hy)

lemma Bar.sum_lap {ι : Type*} {s : Finset ι} {a : ι → Field N} (hd : Geometry d)
    (hc : ∀ i ∈ s, ∀ y ∈ d.Ω, ContDiffAt ℝ 2 (a i) y)
    (h : ∀ i ∈ s, Bar d n (Lap (a i))) : Bar d n (Lap (fun y => ∑ i ∈ s, a i y)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty,Lap,InnerProductSpace.laplacian_const]
    exact fun _ _ => .const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have ht := ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
      (fun j hj => h j (Finset.mem_insert_of_mem hj))
    intro x hx
    refine (((h i (Finset.mem_insert_self ..)) x hx).plus (ht x hx) hd.isOpen).congr
      hd.isOpen (Eventually.of_forall fun y hy => ?_)
    have hs : ContDiffAt ℝ 2 (fun z => ∑ j ∈ s, a j z) y :=
      ContDiffAt.sum fun j hj => hc j (Finset.mem_insert_of_mem hj) y hy
    exact (hc i (Finset.mem_insert_self ..) y hy).laplacian_add hs

lemma Bar.lap (hd : Geometry d) (hf : Bar d (n+2) f)
    (hc : ∀ x ∈ d.Ω, ContDiffAt ℝ 2 f x) : Bar d n (Lap f) := by
  intro x hx
  refine (AtB.sum (s := Finset.univ) (v := fun i => D (D f (standard i)) (standard i))
    hd.isOpen fun i _ => ((hf.coord i).coord i) x hx).congr hd.isOpen ?_
  exact Eventually.of_forall fun y hy => lap_d (hc y hy)

end Corner.Up

