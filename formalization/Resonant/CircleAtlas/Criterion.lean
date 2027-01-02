module
public import Resonant.CircleAtlas.Labels
public import Resonant.PhaseLift.Curve

@[expose] public noncomputable section
namespace Corner.CircleAtlas
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
variable {θ φ ρ₀ ν : E 1} {z w₀ : E 2} {R : ℝ}
open CircleFrame PhaseFiber PhaseAtlas RootAnnulus
variable {v u₀ : E 1} {W₀ F₀ G₀ : E 2 → E 2} {Φ₀ : E 2 → ℝ} {γ : E 1 → E 1}
open CircleNormal
variable {L₀ : E 1 →L[ℝ] E 1} {P : E 1 → E 1 → E 2}

theorem sufficient (ha : 0 < a) (hb : 0 < b) : DilateField.Sufficient a b := by
  let R := radius a b
  have hR : 0 < R := RootAnnulus.positive ha hb
  obtain ⟨d,⟨hd,hd'⟩,hw⟩ := ((eventually_mem_nhdsWithin.and
    (Azimuth.small.eventually (gt_mem_nhds (half_pos hR)))).and (control ha hb).window).exists
  obtain ⟨s,⟨hs,hs'⟩,hh⟩ := ((eventually_mem_nhdsWithin.and
    (Azimuth.small.eventually (gt_mem_nhds hR))).and (locate (k := 2) ha hb)).exists
  obtain ⟨ε,hε,he,hf⟩ := (eventually_mem_nhdsWithin.and (hw.and (hh d hd))).exists
  refine ⟨ε,hε,R+1,by positivity,fun {Φ W F r t} _ hr H => ?_⟩
  obtain ⟨z,hz⟩ := hf (by linarith : s < r) H
  by_cases ht : t < 0
  · rw [DilateField.sign,ite_eq_left ht] at H
    have hw' := he hr H.toComparison
    obtain ⟨γ,hγ⟩ := hw'.solve
    have g : Graph (circle R) γ Φ W F (DilateField.base (radial b) (-a))
        (scalar 1 (2*a)) a d r ε 0 :=
      ⟨H,hw',hγ,fun θ v hv => bij θ (by linarith),robust ha⟩
    have h := assemble ht hd' (z := z) (by linarith [hz.center.1]) g
      (fun x hx => (hz.rest x hx).2)
    exact h.complete H.potential hz.center hz.mem
  · exact RootAnnulus.complete (le_of_not_gt ht) hz Φ

theorem criterion : PhaseLift.Criterion := fun _ _ => sufficient

end Corner.CircleAtlas
