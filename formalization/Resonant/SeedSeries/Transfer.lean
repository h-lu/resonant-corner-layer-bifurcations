module
public import Resonant.SeedSeries.Parts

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

lemma Tier.mix (hy : Tier O m S Y) (ho : Patch O) (hs : Stable O S) :
    Tier O (m-1) S (RefBuild.mixed rho Y) := by
  apply hy.mixed ho
  rintro _ f _ ⟨p,hp,rfl⟩ hf
  exact mix_order ho hs hp hf m

lemma Tier.lap (hy : Tier O m S Y) (ho : Patch O) (hs : Stable O S) :
    Tier O (m-2) S (RefBuild.slow Y) := by
  apply hy.slow ho
  rintro _ f _ ⟨p,hp,rfl⟩ hf
  exact lap_order ho hs hp hf m

lemma mix_top (ho : Patch O) (hs : Stable O S) (hp : S p) (hf : Admissible f) (m : ℕ) :
    Tier O (m+1) S (RefBuild.mixed rho (tensor (term (m+1) p) f) -
      tensor (term m p) ((2*((m+1:ℕ):ℝ)) • deriv f)) := by
  refine (mix_high ho hs hp hf.der m).congr fun x hx => ?_
  rw [Pi.sub_apply,Pi.sub_apply,spatial_mix (ho.ne hx)
    (term_smooth ho (hs.smooth hp) _ _ hx)]

lemma lap_top (ho : Patch O) (hs : Stable O S) (hp : S p) (hf : Admissible f) (m : ℕ) :
    Tier O (m+1) S (RefBuild.slow (tensor (term (m+2) p) f) -
      tensor (term m p) ((((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)) • f)) := by
  refine (lap_high ho hs hp hf m).congr fun x hx => ?_
  rw [Pi.sub_apply,Pi.sub_apply,spatial_lap (term_smooth ho (hs.smooth hp) _ _ hx)]

lemma mixed_sub (ho : Patch O) (hy : Reg O Y) (hz : Reg O Z) :
    EqOn (RefBuild.mixed rho (Y-Z)) (RefBuild.mixed rho Y-RefBuild.mixed rho Z) O := by
  intro x hx
  have he := mixed_linear ho.isOpen ho.signed (hy.sub hz) hz hx
  rw [sub_add_cancel,Pi.add_apply] at he
  exact eq_sub_of_add_eq he.symm

lemma slow_sub (hy : Reg O Y) (hz : Reg O Z) :
    EqOn (RefBuild.slow (Y-Z)) (RefBuild.slow Y-RefBuild.slow Z) O := by
  intro x hx
  have he := slow_linear (hy.sub hz) hz hx
  rw [sub_add_cancel,Pi.add_apply] at he
  exact eq_sub_of_add_eq he.symm

end Corner.SeedSeries
