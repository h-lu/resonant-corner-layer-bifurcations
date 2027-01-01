module
public import Resonant.Concentration.Peaks

@[expose] public noncomputable section
namespace Corner.Concentration
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {n : ℕ} {z u w : E N} {a b M R K L t ε : ℝ} {S : Set (E N)}
    {f g φ : Field N} {U : Family N}
open Physical Counting
variable {c A B : ℝ}

open Folds Up

lemma smooth_mode (p : Lower d U c C h) (hs : Smooth d.closed (U h))
    (hm : Mode d h (U h) a φ) : Smooth d.Ω φ := by
  let P : Base N := ⟨d,p.geom⟩
  let _ : CompactSpace (↥P.d.closed) := isCompact_iff_compactSpace.mp P.ok.compact
  let g : Field N := fun x => 1-(Z d U h x-a)/h^2
  have hg : Smooth P.d.closed g := by
    intro x hx
    exact contDiffAt_const.sub ((((contDiffAt_const.mul
      ((hs _ hx).sub (p.geom.mean_smooth _ hx))).div_const h).sub contDiffAt_const).div_const _)
  let w := res P (cont hm.1)
  have he : w = Folds.S P (restricted P hg * w) := by
    have ht : (1:ℝ) • w = Folds.S P (restricted P hg * w) := by
      apply classical_eq_open one_pos hm.1 (fun _ => rfl)
      intro z _
      change 1*(φ z-Lap φ z) = (1-(Z d U h z-a)/h^2)*φ z
      have hh := p.pos
      field_simp
      linarith only [lap_eq p hm z.2]
    simpa using ht
  let I : Opens ℝ := ⊤
  have hu : ∀ n, Curve I P n (fun _ => w) := by
    intro n
    induction n with
    | zero => exact contDiffOn_const
    | succ n ih => exact ((curve_const P hg n I).mul ih).S.congr fun _ _ => he
  obtain ⟨W,hW,h⟩ := represent_curve hu (show (0:ℝ) ∈ I from trivial)
  intro x hx
  have hr : ContDiffAt ℝ ∞ (W 0) x :=
    (h.self_of_nhds x (subset_closure hx)).comp (f := fun y => (0,y)) x
      (contDiffAt_const.prodMk contDiffAt_id)
  exact hr.congr_of_eventuallyEq ((p.geom.isOpen.eventually_mem hx).mono fun z hz =>
    (hW.self_of_nhds ⟨z,subset_closure hz⟩).symm)

end Corner.Concentration
