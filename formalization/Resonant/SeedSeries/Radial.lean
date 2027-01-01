module
public import Resonant.SeedSeries.Quadrupole

@[expose] public noncomputable section
namespace Corner.SeedSeries
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z F G : E N → Line} {W : Coeff N}
open Shell ShellInvariant
variable {S T P : Field N → Prop} {J : Retraction v}
open NormalODE
variable {ρ : Field N}

structure Rot (O : Set (E N)) (p : Field N) : Prop where
  smooth : Smooth O p
  fixed : ∀ g : E N ≃ₗᵢ[ℝ] E N, Fixed g O p

lemma Rot.const (O : Set (E N)) (a : ℝ) : Rot O (fun _ => a) :=
  ⟨fun _ _ => contDiffAt_const,fun _ _ _ => rfl⟩

lemma Rot.add (hp : Rot O p) (hq : Rot O q) : Rot O (p+q) :=
  ⟨fun _ hx => (hp.smooth _ hx).add (hq.smooth _ hx),fun g x hx => by
    rw [Pi.add_apply,Pi.add_apply,hp.fixed g x hx,hq.fixed g x hx]⟩

lemma Rot.mul (hp : Rot O p) (hq : Rot O q) : Rot O (p*q) :=
  ⟨fun _ hx => (hp.smooth _ hx).mul (hq.smooth _ hx),fun g x hx => by
    rw [Pi.mul_apply,Pi.mul_apply,hp.fixed g x hx,hq.fixed g x hx]⟩

lemma Rot.pow (hp : Rot O p) (n : ℕ) : Rot O (p^n) :=
  ⟨fun _ hx => (hp.smooth _ hx).pow n,fun g x hx => by
    rw [Pi.pow_apply,Pi.pow_apply,hp.fixed g x hx]⟩

lemma Patch.rho_rot (ho : Patch O) : Rot O rho :=
  ⟨ho.signed,fun g x _ => by rw [rho,rho,g.norm_map]⟩

lemma Patch.curv_rot (ho : Patch O) : Rot O curvature :=
  ⟨ho.curv,fun g x _ => by rw [curvature,curvature,g.norm_map]⟩

lemma Rot.lap (hp : Rot O p) (ho : Patch O) : Rot O (Lap p) :=
  ⟨fun _ hx => Zoom.lap_inf (hp.smooth _ hx),fun g => (hp.fixed g).lap ho.isOpen⟩

lemma Rot.d (hp : Rot O p) (ho : Patch O) : Rot O (radialD p) := by
  refine ⟨fun _ hx => d_smooth (ho.ne hx) (hp.smooth _ hx),fun g x hx => ?_⟩
  rw [radialD,radialD,(hp.fixed g).grad ho.isOpen hx,
    (ho.rho_rot.fixed g).grad ho.isOpen hx,g.inner_map_map]

lemma Rot.parallel (hp : Rot O p) (ho : Patch O) (hx : x ∈ O) :
    ∃ a : ℝ, a • x = gradient p x := by
  let V := Submodule.span ℝ ({x} : Set (E N))
  have he : V.reflection x = x :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.subset_span (mem_singleton x))
  have ht := (hp.fixed V.reflection).grad ho.isOpen hx
  rw [he] at ht
  exact Submodule.mem_span_singleton.mp ((V.reflection_eq_self_iff _).mp ht.symm)

lemma Rot.ray (hp : Rot O p) (hx : x ∈ O) (he : ‖x‖ = ‖y‖) : p y = p x := by
  let g := (Submodule.span ℝ ({x-y} : Set (E N)))ᗮ.reflection
  exact (congrArg p (Submodule.reflection_sub he)).symm.trans (hp.fixed g x hx)

def eigCoeff (x : E N) := -(Harmonic.eigen N 2 / ‖x‖^2)

lemma Patch.eig_rot (ho : Patch O) : Rot O eigCoeff := by
  refine ⟨fun _ hx => ?_,fun g x _ => by rw [eigCoeff,eigCoeff,g.norm_map]⟩
  exact (contDiffAt_const.div (contDiffAt_id.norm_sq ℝ)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (ho.ne hx)))).neg

end Corner.SeedSeries
