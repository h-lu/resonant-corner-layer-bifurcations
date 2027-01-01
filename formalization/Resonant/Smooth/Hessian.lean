module
public import Resonant.Smooth.Half

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


lemma Half.clm {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {p : E N → P →L[ℝ] Q} {w : E N → P}
    (h : Half x p) (h' : Half x w) : Half x (fun y => p y (w y)) :=
  h'.bil h (ContinuousLinearMap.apply ℝ Q)

lemma half_apply {p : E N → E N →L[ℝ] ℝ}
    (h : ∀ v, Half x (fun y => p y v)) {w : E N → E N}
    (hw : ContDiffAt ℝ 1 w x) : Half x (fun y => p y (w y)) := by
  have ht (i : Fin N) : Half x (fun y => w y i * p y (standard i)) :=
    (Half.of_c1 (((EuclideanSpace.proj i : E N →L[ℝ] ℝ).contDiff.contDiffAt).comp x hw)).mul (h _)
  refine (Half.sum (s := Finset.univ) (g := fun i y => w y i * p y (standard i))
    (fun i _ => ht i)).congr (Eventually.of_forall fun y => ?_)
  simpa only [map_sum,map_smul,smul_eq_mul] using (congrArg (p y) (vector_sum (w y))).symm

structure C2H (x : E N) (f : Field N) : Prop where
  smooth : ContDiffAt ℝ 2 f x
  entries : ∀ v w, Half x (fun y => Hess f y v w)

lemma C2H.of_diag (hf : ContDiffAt ℝ 2 f x)
    (hh : ∀ v, Half x (fun y => Hess f y v v)) : C2H x f := by
  refine ⟨hf,fun v w => ?_⟩
  refine ((((hh (v+w)).sub (hh v)).sub (hh w)).div (Half.const 2) (by norm_num)).congr ?_
  filter_upwards [hf.eventually (by decide)] with y hy
  simp only [map_add,add_apply,Hess_symm hy w v]
  ring

lemma C2H.comp (hf : C2H (F x) f) (hF : ContDiffAt ℝ 3 F x) : C2H x (f ∘ F) := by
  refine .of_diag (hf.smooth.comp x (hF.of_le (by decide))) fun v => ?_
  have h₁ := (hF.fderiv_right (by decide : (2:ℕ∞ω)+1 ≤ 3))
  have h₂ := h₁.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)
  have hv : ContDiffAt ℝ 1 (fun y => fderiv ℝ F y v) x :=
    (h₁.of_le (by decide)).clm_apply contDiffAt_const
  have hw : ContDiffAt ℝ 1 (fun y => fderiv ℝ (fderiv ℝ F) y v v) x :=
    (h₂.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hd := hf.smooth.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)
  have hf' : ContDiffAt ℝ 1 F x := hF.of_le (by decide)
  have ha : Half x (fun y => Hess f (F y) (fderiv ℝ F y v) (fderiv ℝ F y v)) := by
    apply half_apply (p := fun y => Hess f (F y) (fderiv ℝ F y v)) _ hv
    intro w
    refine (half_apply (p := fun y => Hess f (F y) w) (fun a =>
      (hf.entries w a).comp hf') hv).congr ?_
    filter_upwards [hf'.continuousAt.eventually (hf.smooth.eventually (by decide))] with y hy
    exact Hess_symm hy _ _
  refine (ha.add (Half.of_c1 ((hd.comp x hf').clm_apply hw))).congr ?_
  filter_upwards [hF.eventually (by decide),hf'.continuousAt.eventually
    (hf.smooth.eventually (by decide))] with y hy hz
  exact Hess_chain (hy.of_le (by decide)) hz v

lemma tangent_half {A : Elliptic.Coeff N} {w : W O} {G : E N → Form N}
    (hN : 0 < N) (h : Elliptic.Bounds O A V) (hs : SymmetricOn O A)
    (hv : LocHalf O V) (hu : Twice w) (he : Equation A V w)
    (hd : RegularDirection O A e G) (v : E N) :
    LocHalf O (fun x => fderiv ℝ (D (precise w) e) x v) := by
  cases N with
  | zero => exact (Nat.lt_irrefl _ hN).elim
  | succ n =>
    obtain ⟨z,hz⟩ := hu e
    have hg := holder_grad h he
    have hh := holder_divergence h (holder_flux hg hd hv) (differentiated h hs hu he hz hd)
    have eq : EqOn (D (precise w) e) (precise z) (O : Set (E (n+1))) :=
      fun y hy => (D_grad ..).trans (partial_precise hg hz hy).symm
    intro x hx
    have ht : Half x (preciseGrad z) := hh x hx
    refine (ht.map (l := fun a => ⟪a,v⟫) (contDiffAt_id.inner ℝ contDiffAt_const)).congr ?_
    filter_upwards [O.isOpen.mem_nhds hx] with y hy
    rw [(eq.eventuallyEq_of_mem (O.isOpen.mem_nhds hy)).fderiv_eq,
      ← inner_gradient_left, (precise_smooth hh).2 hy]

end Corner.Up

