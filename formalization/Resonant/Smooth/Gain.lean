module
public import Resonant.Smooth.Product
public import Resonant.Smooth.Directions

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
open Folds Nonlinear
variable {P : Base N}


/-- Regularity of the original inverse, on solutions initially C¹ up
to the boundary and classical in the open set. -/
def Gain (d : Data N) (n : ℕ) : Prop :=
  ∀ g, Nice d g → Bar d n (g - Lap g) → Bar d (n+2) g

lemma Nice.realize (hd : Geometry d) (hg : Nice d g) (hb : Bar d n (g - Lap g)) :
    ∃ u, ClassicalField d u ∧ Same d u g ∧ Bar d 2 u := by
  obtain ⟨f,hf,he⟩ := hb.extension hd
  let P : Base N := ⟨d,hd⟩
  let z := res P (f := f) (fun x _ => (hf x).continuous.continuousWithinAt)
  obtain ⟨u,hu,_,hL,ha⟩ := S_base P (f := fun y => (g - Lap g) y) z (hb.mono (Nat.zero_le n))
    (fun x hx => (he hx).symm.trans (extn_eq z (subset_closure hx)).symm)
  have hc : Nice d u := ⟨fun _ hx => (hu.1 _ hx).of_le (by decide),
    fun _ hx => hu.1 _ (subset_closure hx),hu.2⟩
  exact ⟨u,hu,hc.unique hd hg (fun x hx =>
    (hL ⟨x,subset_closure hx⟩).trans (he hx)),ha⟩

lemma gain_zero (hd : Geometry d) : Gain d 0 := by
  intro g hg hb
  obtain ⟨u,_,he,ha⟩ := hg.realize hd hb
  exact ha.congr hd (fun _ hx => (he (subset_closure hx)).symm)

lemma act_components (F : E N → E N) (g : Field N) :
    act F g = fun y => ∑ i : Fin N, F y i * D g (standard i) y := by
  funext y
  simpa only [act,D,map_sum,map_smul,smul_eq_mul] using
    (congrArg (fderiv ℝ g y) (vector_sum (F y))).symm

lemma components_c (hF : ContDiff ℝ (n+3:ℕ) F) (i : Fin N) :
    ContDiff ℝ (n+3:ℕ) (fun y => F y i) :=
  (EuclideanSpace.proj i : E N →L[ℝ] ℝ).contDiff.comp hF

lemma components_b (d : Data N) (hF : ContDiff ℝ (n+3:ℕ) F) (i : Fin N) :
    Bar d (n+2) (fun y => F y i) :=
  fun _ _ => AtB.from_c (components_c hF i).contDiffAt

lemma act_nice (hd : Geometry d) (hg : ClassicalField d g)
    (hL : Bar d (n+1) (Lap g)) (hF : ContDiff ℝ (n+3:ℕ) F)
    (hne : Neumann d (act F g)) : Nice d (act F g) := by
  refine ⟨fun y hy => ((hg.1 y hy).fderiv_right
    (by decide : (1:ℕ∞ω)+1 ≤ 2)).clm_apply (hF.contDiffAt.of_le (by norm_cast; omega)),
    fun y hy => ?_,hne⟩
  rw [act_components]
  exact ContDiffAt.sum fun i _ =>
    ((components_c hF i).contDiffAt.of_le (by norm_cast; omega)).mul
      (differentiated hd hg (hL.mono (by omega)) _ hy).1

lemma act_lap (hd : Geometry d) (hg : ClassicalField d g) (hb : Bar d (n+2) g)
    (hL : Bar d (n+1) (Lap g)) (hF : ContDiff ℝ (n+3:ℕ) F) :
    Bar d n (Lap (act F g)) := by
  rw [act_components]
  have ha (i : Fin N) (y) (_ : y ∈ d.Ω) : ContDiffAt ℝ 2 (fun z => F z i) y :=
    (components_c hF i).contDiffAt.of_le (by norm_cast; omega)
  have ht (i : Fin N) (y) (hy : y ∈ d.Ω) := differentiated hd hg (hL.mono (by omega)) (standard i) hy
  refine Bar.sum_lap (a := fun i y => F y i * D g (standard i) y) hd
    (fun i _ y hy => (ha i y hy).mul (ht i y hy).1) (fun i _ => ?_)
  have h := components_b d hF i
  exact Bar.product_lap hd (ha i) (fun y hy => (ht i y hy).1) h.down (hb.coord i)
    (h.lap hd (ha i)) ((hL.coord i).congr hd (fun y hy => (ht i y hy).2))

lemma Gain.act (ih : Gain d n) (hd : Geometry d) (hg : ClassicalField d g)
    (hb : Bar d (n+2) g) (hL : Bar d (n+1) (Lap g)) (hF : ContDiff ℝ (n+3:ℕ) F)
    (hne : Neumann d (Up.act F g)) : Bar d (n+2) (Up.act F g) := by
  have h : Bar d (n+1) (Up.act F g) :=
    fun x hx => (hb x hx).along hd.isOpen fun i => (components_b d hF i).down x hx
  exact ih _ (act_nice hd hg hL hF hne) (h.down.minus (act_lap hd hg hb hL hF) hd)

lemma Gain.hess (ih : Gain d n) (hd : Geometry d) (hg : ClassicalField d g)
    (hb : Bar d (n+2) g) (hL : Bar d (n+1) (Lap g)) (hF : ContDiff ℝ (n+3:ℕ) F)
    (hne : Neumann d (Up.act F g)) (v : E N) :
    Bar d (n+1) (fun y => Hess g y v (F y)) := by
  have h₁ := (ih.act hd hg hb hL hF hne).dir hd v
  have h₂ : Bar d (n+1) (Up.act (fun y => fderiv ℝ F y v) g) := by
    intro y hy
    apply (hb y hy).along (F := fun y => fderiv ℝ F y v) hd.isOpen
    intro i
    apply AtB.from_c
    exact (EuclideanSpace.proj i : E N →L[ℝ] ℝ).contDiff.contDiffAt.comp y
      ((hF.contDiffAt.fderiv_right (by exact_mod_cast le_refl (n+3))).clm_apply contDiffAt_const)
  refine (h₁.minus h₂ hd).congr hd fun y hy => ?_
  change Hess g y v (F y) = D (Up.act F g) v y - Up.act (fun z => fderiv ℝ F z v) g y
  rw [D,d_act (hg.1 _ (subset_closure hy)) (hF.differentiable (by simp) _),Up.act,add_sub_cancel_left]

end Corner.Up

