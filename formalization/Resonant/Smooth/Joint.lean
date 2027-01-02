module
public import Resonant.Smooth.Curve

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
open Folds Nonlinear Asymptotics
variable {P : Base N}
variable {z w : X P} {p q : Fin N → X P}
variable {A B' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B']
  [NormedSpace ℝ B'] {I : Opens ℝ} {t : ℝ} {u v : ℝ → X P}


lemma Curve.derivative (hu : Curve I P n u) : Curve I P n (deriv u) := by
  obtain ⟨A,_,_,_,L,h⟩ := models P n
  obtain ⟨w,hw,he⟩ := (h.curves I _).mp hu
  refine (h.curves _ _).mpr ⟨deriv w,hw.deriv_of_isOpen I.isOpen (by simp),fun t ht => ?_⟩
  have hh := L.hasFDerivAt.comp_hasDerivAt t
    ((hw.contDiffAt (I.isOpen.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  exact (hh.congr_of_eventuallyEq ((EqOn.eventuallyEq_of_mem
    (show EqOn u (L ∘ w) (I : Set ℝ) from fun s hs => (he s hs).symm)
    (I.isOpen.mem_nhds ht)))).deriv.symm

def joint (u : ℝ → X P) (y : ℝ × E N) := extn (u y.1) y.2

lemma joint_cont (hu : ContinuousOn u (I : Set ℝ)) :
    ContinuousOn (joint u) ((I : Set ℝ) ×ˢ P.d.closed) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let D := (I : Set ℝ) ×ˢ P.d.closed
  let a := fun p : D => (⟨p.val.1,p.property.1⟩ : (I : Set ℝ))
  let b := fun p : D => (⟨p.val.2,p.property.2⟩ : P.d.closed)
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have h := ((continuousOn_iff_continuous_domRestrict.mp hu).comp ha).eval hb
  exact h.congr fun p => (extn_eq _ p.property.2).symm

lemma joint_contAt (hu : ContinuousAt u t) (hx : x ∈ P.d.Ω) :
    ContinuousAt (joint u) (t,x) := by
  have h : ContinuousAt (fun y : ℝ × E N => extn (u t) y.2) (t,x) :=
    by
      have h₁ : ContinuousAt (extn (u t)) x :=
        (extn_cont (u t)).continuousAt (mem_of_superset (P.ok.isOpen.mem_nhds hx) subset_closure)
      exact h₁.comp (x := (t,x)) continuousAt_snd
  have hh : Tendsto (fun y : ℝ × E N => ‖u y.1 - u t‖) (𝓝 (t,x)) (𝓝 0) := by
    simpa [Function.comp_def] using! ((hu.comp (x := (t,x)) continuousAt_fst).sub
      (continuousAt_const (y := u t))).norm.tendsto
  have ha : Tendsto (fun y : ℝ × E N => extn (u y.1 - u t) y.2) (𝓝 (t,x)) (𝓝 0) :=
    squeeze_zero_norm (fun _ => extn_norm ..) hh
  simpa [ext_sub,joint,ContinuousAt,Function.comp_def] using! ha.add h.tendsto

def jointD (u : ℝ → X P) (t : ℝ) (x : E N) (p : Fin N → X P) : ℝ × E N →L[ℝ] ℝ :=
  extn (deriv u t) x • (ContinuousLinearMap.fst ℝ ℝ (E N)) +
    (atForm p x).comp (ContinuousLinearMap.snd ℝ ℝ (E N))

lemma joint_deriv (hu : DifferentiableAt ℝ u t) (hx : x ∈ P.d.Ω)
    (h : Grad (u t) p) : HasFDerivAt (joint u) (jointD u t x p) (t,x) := by
  let c := extn (deriv u t) x
  let F := fun y : ℝ × E N => c * (y.1-t) + extn (u t) y.2
  have hh : HasFDerivAt (fun y : ℝ × E N => extn (u t) y.2)
      ((atForm p x).comp (ContinuousLinearMap.snd ℝ ℝ (E N))) (t,x) := by
    exact HasFDerivAt.comp (g := extn (u t)) (f := Prod.snd) (t,x) (h.has hx) hasFDerivAt_snd
  have hf : HasFDerivAt F (jointD u t x p) (t,x) :=
    (((ContinuousLinearMap.fst ℝ ℝ (E N)).hasFDerivAt.sub_const t).const_smul c).add
      hh
  let w := joint (dslope u t)
  have hc : ContinuousAt w (t,x) := joint_contAt (continuousAt_dslope_same.mpr hu) hx
  have h₀ : w (t,x) = c := by simp [w,joint,dslope_same,c]
  have he : (fun y : ℝ × E N => (w y - c) * (y.1 - t)) =o[𝓝 (t,x)] fun y => y - (t,x) := by
    apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    have ht : Tendsto (fun y => ‖w y - c‖) (𝓝 (t,x)) (𝓝 0) := by
      simpa [h₀] using (hc.sub (continuousAt_const (y := c))).norm.tendsto
    filter_upwards [ht.eventually (Iio_mem_nhds hε)] with y hy
    rw [norm_mul]
    exact mul_le_mul (le_of_lt hy) (norm_fst_le (y - (t,x))) (norm_nonneg _) hε.le
  refine hasFDerivAt_iff_isLittleO.mpr
    ((he.add (hasFDerivAt_iff_isLittleO.mp hf)).congr ?_ fun _ => rfl)
  intro y
  have h₁ : (y.1-t) * w y = extn (u y.1) y.2 - extn (u t) y.2 := by
    have h' := congrArg (fun z => extn z y.2) (sub_smul_dslope u t y.1)
    simpa only [w,joint,ext_smul,ext_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] using h'
  simp only [F,joint]
  linear_combination h₁

end Corner.Up

