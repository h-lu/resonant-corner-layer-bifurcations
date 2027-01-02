module
public import Resonant.Smooth.Hessian

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}

lemma half_succ {O : Opens (E (n+1))} {u : W O} {V : Field (n+1)}
    (hV : LocHalf O V) (hb : ∃ C, ∀ x ∈ O, ‖V x‖ ≤ C)
    (hu : Equation (fun _ => 1) V u) :
    ContDiffOn ℝ 2 (precise u) (O : Set (E (n+1))) ∧
    (∀ x ∈ O, Lap (precise u) x = V x * precise u x) ∧
    ⇑(W1p.gradient u) =ᵐ[volume.restrict (O : Set (E (n+1)))] gradient (precise u) := by
  have h := laplace_bounds hV.cont hb
  obtain ⟨hg,hg'⟩ := precise_smooth (holder_grad h hu)
  let f := fun x => -(V x * precise u x)
  have hm : MemLp f 2 (volume.restrict (O : Set (E (n+1)))) :=
    (show MemLp (fun x => V x * precise u x) 2 _ from
      h.lp.mul ((Lp.memLp _).ae_eq (ae_precise u))).neg
  have hs (v : Elliptic.W₀ O) : energyFormH1 (fun _ => 1) 0 0 u (v : W O) =
      ∫ x in (O : Set (E (n+1))), f x * W1p.value (v : W O) x := by
    refine (source h hu v).trans (integral_congr_ae ?_)
    filter_upwards [ae_precise u] with y hy
    simp [f,hy]
  obtain ⟨h₂,he⟩ := contDiffOn_preciseRepresentative_and_neg_laplacian_eq
    half_pos' half_lt_one hm hs le_rfl (fun x hx =>
      ((show Half x V from hV x hx).mul (Half.of_c1 (hg.contDiffAt (O.isOpen.mem_nhds hx)))).neg)
  refine ⟨h₂,fun y hy => neg_injective (he y hy),(ae_grad u).trans ?_⟩
  filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with y hy
  exact (hg' hy).symm


lemma half_interior {z : W O}
    (hN : 0 < N) (hV : LocHalf O V) (hb : ∃ C, ∀ x ∈ O, ‖V x‖ ≤ C)
    (hu : Equation (fun _ => 1) V z) :
    ContDiffOn ℝ 2 (precise z) (O : Set (E N)) ∧
    (∀ x ∈ O, Lap (precise z) x = V x * precise z x) ∧
    ⇑(W1p.gradient z) =ᵐ[volume.restrict (O : Set (E N))] gradient (precise z) ∧
    (∀ x ∈ O, C2H x (precise z)) := by
  obtain ⟨h₂,h₃,h₄⟩ : ContDiffOn ℝ 2 (precise z) (O : Set (E N)) ∧
      (∀ x ∈ O, Lap (precise z) x = V x * precise z x) ∧
      ⇑(W1p.gradient z) =ᵐ[volume.restrict (O : Set (E N))] gradient (precise z) := by
    cases N with
    | zero => exact (Nat.lt_irrefl _ hN).elim
    | succ n => exact half_succ hV hb hu
  refine ⟨h₂,h₃,h₄,fun x hx => ⟨h₂.contDiffAt (O.isOpen.mem_nhds hx),fun v w => ?_⟩⟩
  obtain ⟨r,hr,hro⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (O.isOpen.mem_nhds hx)
  let P : Opens (E N) := ⟨ball x r,isOpen_ball⟩
  have hP : P ≤ O := ball_subset_closedBall.trans hro
  have hx' : x ∈ P := mem_ball_self hr
  have h := laplace_bounds hV.cont hb
  have hw := twice (B := P) h hu isBounded_ball.isCompact_closure
    (closure_ball_subset_closedBall.trans hro)
  have hd : RegularDirection P (fun _ => 1) w (fun _ => 0) :=
    ⟨fun y _ => line_const _ y _,⟨_,(LipschitzWith.const _).lipschitzOnWith⟩⟩
  have hs : SymmetricOn P (fun _ => 1) := by
    intro y _ a b
    simp only [op,id_bilinear,real_inner_comm a]
  refine Half.congr (tangent_half hN (h.mono hP) hs (fun y hy => hV y (hP hy)) hw
    (hu.mono hP) hd v x hx') ?_
  filter_upwards [P.isOpen.mem_nhds hx'] with y hy
  have he := (precise_restrict hP z).eventuallyEq_of_mem (P.isOpen.mem_nhds hy)
  have he' : D (precise (W1p.restrictL hP z)) w =ᶠ[𝓝 y] D (precise z) w :=
    he.fderiv.mono fun _ h => congrArg (fun L : E N →L[ℝ] ℝ => L w) h
  rw [he'.fderiv_eq,D_deriv (h₂.contDiffAt (O.isOpen.mem_nhds (hP hy)))]

end Corner.Up

