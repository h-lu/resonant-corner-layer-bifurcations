module
public import Resonant.Slow.Recursion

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
variable {B Z₁ : Coeff N}

def drive (T : Collar d) (F : E N → Line) : Coeff N
  | 0 => rd F 2
  | 1 => mixed T.ρ F
  | 2 => slow F
  | _+3 => 0

lemma drive_rapid (q : Patch d D T K) (hf : Rapid (region T) K F) :
    SeriesBound T K (drive T F) := by
  intro n
  match n with
  | 0 => exact hf.line 2
  | 1 => exact hf.mixed (region_open T) q.compact.isClosed (coord_smooth T)
  | 2 => exact hf.slow (region_open T) q.compact.isClosed
  | _+3 => exact Rapid.zero ..

lemma drive_eq (T : Collar d) (F : E N → Line) (n : ℕ) (h : ℝ) (x : E N) :
    innerSum T.ρ (drive T F) (n+2) h x =
      sample T.ρ h (rd F 2) x + h * sample T.ρ h (mixed T.ρ F) x +
        h^2 * sample T.ρ h (slow F) x := by
  unfold innerSum trunc
  induction n with
  | zero =>
    simp [Finset.sum_range_succ,RefBuild.value,drive,sample]
  | succ n ih =>
    rw [Finset.sum_range_succ _ (n+3),ih]
    simp [RefBuild.value,drive]

lemma drive_lap (q : Patch d D T K) (hf : Rapid (region T) K F) (hh : 0 < h) (n : ℕ) :
    innerSum T.ρ (drive T F) (n+2) h = h^2 • Lap (sample T.ρ h F) := by
  ext x
  rw [drive_eq,Pi.smul_apply,hf.lap q,smul_eq_mul]
  field_simp
  ring

theorem formal_drive (hd : Geometry d) (hv : Calibrated v) (hl : Label d D)
    (hw : RefBuild.Tube v d D T W) (M : Annulus.Frame d D ρ)
    (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (hf : ShiftedSolve v.lower (iteratedDeriv 2 χ) w 0) :
    let K := Locality.strip d D M.outer
    let B := drive T (input M T χ)
    Patch d D T K ∧ SeriesBound T K B ∧
    (∀ h > 0, ∀ n, innerSum T.ρ B (n+2) h = h^2 • Lap (M.second χ h)) ∧
    ∃ Y, Formal T K W B Y ∧ ∀ y ∈ D, Y 0 y = push (Zoom.root d y) w := by
  have q := patch hd hl T M.inner.stop
  have hi := input_rapid hd M T hc hs
  have hb := drive_rapid q hi
  obtain ⟨Y,hy⟩ := formal hv q hw hb
  refine ⟨q,hb,fun h hh n => ?_,Y,hy,fun y hy' => ?_⟩
  · rw [drive_lap q hi hh n,read_input hl]
  have hx : y ∈ region T := chart_point hd T (hl.1 hy') |>.1
  exact (hy.unique y hx _ (surface_solve hd hl M hw hc hf hy')).symm


end Corner.Slow
