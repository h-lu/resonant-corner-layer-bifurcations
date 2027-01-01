module
public import Resonant.Slow.Rapid

@[expose] public noncomputable section
namespace Corner.Slow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Physical Outside NormalODE RefBuild
variable {N : ℕ} {d : Data N} {D K O S : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {T : Collar d} {i k n j : ℕ} {m : ℤ}
  {W Y : Coeff N} {F G Z₀ : E N → Line} {M : Annulus.Frame d D ρ}

lemma no_resonance (hv : Calibrated v) (hp : Positive O f) (S : Set (E N)) (hx : x ∈ O) :
    RegularShift (branch v S f x) 0 := by
  rw [branch,regular_iff (hp.2 _ hx),zero_div]
  split
  · exact hv.no_zero
  exact upper_regular hv

lemma zero_solve (χ : Line) : ShiftedSolve χ 0 0 0 := by
  refine ⟨contDiff_const,?_,fun s => ?_⟩
  · simp
  simp [A]

theorem inverse (hv : Calibrated v) (hs : Split O S) (hp : Positive O f)
    (hf : Rapid O K F) :
    ∃ Z, Rapid O K Z ∧ ∀ x ∈ O,
      ShiftedSolve (branch v S f x) (F x) (Z x) 0 ∧
        ∀ w, ShiftedSolve (branch v S f x) (F x) w 0 → w = Z x := by
  obtain ⟨Z,hz,he⟩ := hs.direct hv hp (q := fun _ => 0)
    (fun _ _ => contDiffAt_const) hf.decay
  have ha : allowed v O S f (fun _ => 0) = O :=
    Set.ext fun x => ⟨fun h => h.1,fun h => ⟨h,no_resonance hv hp S h⟩⟩
  rw [ha] at hz he
  let Y := fun x => if x ∈ O then Z x else 0
  have hy : EqOn Y Z O := fun x hx => ite_eq_left hx
  refine ⟨Y,⟨fun m => (hz m).congr hs.op hy,?_⟩,fun x hx => ?_⟩
  · intro x hx
    by_cases ho : x ∈ O
    · rw [hy ho]
      exact ((he x ho).2 0 (by rw [hf.off x hx]; exact zero_solve _)).symm
    exact ite_eq_right ho
  rw [hy hx]
  exact he _ hx

theorem principal_solve (hd : Geometry d) (hv : Calibrated v) (hl : Label d D)
    (hw : RefBuild.Tube v d D T W) (hf : Rapid (region T) K F) :
    ∃ Z, Rapid (region T) K Z ∧ ∀ x ∈ region T,
      act (W 0) Z x = F x ∧ ∀ w, ShiftedSolve (W 0 x) (F x) w 0 → w = Z x := by
  obtain ⟨Z,hz,he⟩ := inverse hv (projected_split hd hl T) (scale_pos hd T) hf
  refine ⟨Z,hz,fun x hx => ?_⟩
  rw [Inner.lead hw]
  refine ⟨funext fun s => ?_,(he x hx).2⟩
  simpa only [NormalODE.act,zero_mul,add_zero] using (he x hx).1.2.2 s


end Corner.Slow
