module
public import Resonant.Folds.Residual
public import Resonant.Folds.Simple

@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}
variable {K U : Set (E N)}
variable {p p' : Y B} {r : X B} {b : ℝ}


lemma allStages.same (hg : Smooth B.d.closed g) (hj : allStages (restricted B hg))
    {f' : Field N} (hs : Singular (B.d.perturb g) h f) (hs' : Singular (B.d.perturb g) h f') :
    Same (B.d.perturb g) f f' := by
  obtain ⟨u,v,hp,hu⟩ := singular_root hg hs
  obtain ⟨w,r,hq,hw⟩ := singular_root hg hs'
  have he : u = w := hj.unique hp hq rfl
  subst w
  exact fun x hx => (hu ⟨x,hx⟩).trans (hw ⟨x,hx⟩).symm

lemma allStages.finite (hg : Smooth B.d.closed g) (hj : allStages (restricted B hg))
    (a b C : ℝ) (ha : 0 < a) (hc : 0 < C) :
    {h ∈ Icc a b | ∃ f, Singular (B.d.perturb g) h f ∧ SupLE (B.d.perturb g) f C}.Finite := by
  have h : Tendsto radius atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨i,hl,hu,hC⟩ := ((h.eventually (eventually_ge_atTop (a^3)⁻¹)).and
    ((h.eventually (eventually_ge_atTop (b^3))).and (h.eventually (eventually_ge_atTop C)))).exists
  exact singular_finite hg (radius_pos i) (hj i).1
    ((inv_le_comm₀ (radius_pos i) (pow_pos ha 3)).mpr hl) hu hc hC

lemma generic_data (B : Base N) (hK : TestBall B.d K) :
    Generic B.d (Changes B.d K) (fun g =>
      (∀ h f, Singular (B.d.perturb g) h f →
        Count (B.d.perturb g) h f {0} 1 ∧
        (∃ φ, Mode (B.d.perturb g) h f 0 φ ∧ cube (B.d.perturb g) φ ≠ 0 ∧
          Pairing (B.d.perturb g) φ (-Lap f) ≠ 0) ∧
        ∀ w, Singular (B.d.perturb g) h w → Same (B.d.perturb g) f w) ∧
      ∀ a b R : ℝ, 0 < a → a ≤ b → 0 < R →
        {h ∈ Icc a b | ∃ f, Singular (B.d.perturb g) h f ∧ SupLE (B.d.perturb g) f R}.Finite) := by
  apply generic_of_joint hK
  intro g hg hj
  refine ⟨fun h f hs => ?_,fun a b R ha _ => hj.finite hg.1 a b R ha⟩
  obtain ⟨u,v,hp,hu⟩ := singular_root hg.1 hs
  have hr := hj.reg hp
  obtain ⟨φ,hφ,hc,hl,_⟩ := hr.physical_data hs.1.1 hs.1.2.1 hu g
  exact ⟨hr.physical_simple hs.1.1 hs.1.2.1 hu g,⟨φ,hφ,hc,hl⟩,fun _ => hj.same hg.1 hs⟩


end Corner.Folds

