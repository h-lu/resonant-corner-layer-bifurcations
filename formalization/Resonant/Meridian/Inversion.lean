module
public import Resonant.Meridian.Units

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}
variable {L : Ladder}
variable {S : Scale} {A : Weight}
variable {u₀ u₁ : graph A} {v₀ v₁ : graph S.A}
variable {P : Problem S}
namespace Realization
variable (D : Realization v M h m) {r t₀ : graph D.scale.A}


include D in
lemma full_inverse (hf : rapidWave f) (hg : CInverse v M h m f g) :
    FormSolve v M h m f (waveJet g) := by
  apply (D.solve (lifted D.scale hg.1) (mem hf)).mpr
  exact lift_test D.scale fun w hw =>
    (D.forced (lifted D.scale hw) (lifted D.scale hg.1) (mem hf)).mp (hg.2.1 w hw)

lemma inverse (hreg : Regular D.prob) (hzero : ¬ ∃ w, CMode v M h m 0 w)
    (hf : rapidWave f) :
    ∃ u, CInverse v M h m f u ∧ FormSolve v M h m f (waveJet u) ∧
      (∀ w, CInverse v M h m f w → w = u) ∧
      ∀ w, FormSolve v M h m f w → w.same (waveJet u) := by
  obtain ⟨r,hr⟩ := (D.prob.solve_iff (rep f)).mpr (fun w hw => by
    rw [D.no_null hreg hzero w hw,map_zero,inner_zero_left])
  obtain ⟨u,hu,hr'⟩ := hreg.solve hf hr
  have heq := lift_ext (S := D.scale) hu hr'
  have hrep := lifted D.scale hu
  rw [← heq] at hrep
  have hs := (D.solve hrep (mem hf)).mpr hr
  have uniq (W : WaveJet) (hw : FormSolve v M h m f W) : W.same (waveJet u) := by
    have k := represent D.scale hw.1
    have he := D.prob.injective_of_null (D.no_null hreg hzero)
      (((D.solve k (mem hf)).mp hw).trans hr.symm)
    rw [he] at k
    exact k.same hrep
  refine ⟨u,⟨hu,fun w hw => hs.2 _ (domain hw),hzero⟩,hs,fun w hw => ?_,uniq⟩
  exact rapid_ext hw.1 hu (uniq _ (D.full_inverse hf hw)).1

end Realization


end Corner.Meridian
