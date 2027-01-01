module
public import Resonant.Folds.Generic
public import Resonant.Smooth.Combine

/-! The full genericity assertion, including joint smoothness of the
physical Neumann branch through each simple singularity. -/
public section
namespace Corner
open Set Filter MeasureTheory Topology Folds
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem genericOffInterface (d : Data N) (hd : Geometry d)
    (K : Set (E N)) (hK : TestBall d K) :
    Generic d (Changes d K) (fun g => SimpleFolds (d.perturb g)) := by
  let B : Base N := ⟨d,hd⟩
  apply generic_of_joint (B := B) hK
  intro g hg hj
  refine ⟨fun h f hs => ?_,fun a b R ha _ => hj.finite hg.1 a b R ha⟩
  obtain ⟨u,v,hp,hu⟩ := singular_root (B := B) hg.1 hs
  have hr := hj.reg hp
  obtain ⟨φ,hφ,hc,hl,he⟩ := hr.physical_data hs.1.1 hs.1.2.1 hu g
  obtain ⟨c⟩ := hr.arc
  obtain ⟨W,hW,hj'⟩ := Up.smooth_arc hg.1 c
  exact ⟨⟨hs.1,hr.physical_simple hs.1.1 hs.1.2.1 hu g,
    φ,hφ,hc,hl,c.realise hg.1 hr hs.1.1 hs.1.2.1 hu he W hW hj'⟩,fun _ => hj.same hg.1 hs⟩

end Corner
