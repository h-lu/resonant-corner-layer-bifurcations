module
public import Resonant.Plumb.Recover
public import Resonant.FiniteMean.First

@[expose] public noncomputable section
namespace Corner.Plumb
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
open Gauge Lens OuterPath Weave FirstTrace
variable {q : ι → ℝ} {U : ι → X → ℝ} {B : ι → X → ℝ} {V : ι → Y → ℝ}
variable {N : ℕ} {M : Setup N} {b : ι → Probe M} {L A : ℝ}
    {p : Probe M} {u : Piece N} {v : Normal} {P : Product M v}
    {d : Data N} {y : E N} {s r t h : ℝ} {c : Sample.Path N} {R : Set (E N)}


variable {K : Set (E N)} {B₁ B₂ : ℝ → Field N}

def PathSmooth (K : Set (E N)) (B : ℝ → Field N) :=
  ∀ t : ℝ, |t| ≤ 1 → ∀ y ∈ K, ContDiffAt ℝ ∞ (Function.uncurry B) (t,y)

lemma change_time (he : B₂ =ᶠ[𝓝 0] B₁) (hb : FieldVariation d K B₁ (speed B₁)) :
    FieldVariation d K B₂ (speed B₂) := by
  have hv : speed B₂ = speed B₁ := funext fun x =>
    (show (fun t => B₂ t x) =ᶠ[𝓝 0] fun t => B₁ t x from
      he.mono fun _ h => congrFun h _).deriv_eq
  rw [hv]
  refine ⟨hb.1,FiniteMean.first_congr hb.2.1 ?_,?_,fun k =>
    FiniteMean.first_congr (hb.2.2.2.1 k) ?_,fun h k =>
    FiniteMean.first_congr (hb.2.2.2.2 h k) ?_⟩
  · exact he.mono fun _ ht => fun _ _ => congrFun ht _
  · filter_upwards [he,hb.2.2.1] with t ht hs
    rw [ht]; exact hs
  · filter_upwards [he] with t ht y _
    rw [ht]
  filter_upwards [he] with t ht y _
  rw [ht]

lemma PathSmooth.extend (h : PathSmooth K B₁) :
    ∃ B : ℝ → Field N, B₁ =ᶠ[𝓝 0] B ∧ ∀ t, ∀ y ∈ K,
      ContDiffAt ℝ ∞ (Function.uncurry B) (t,y) := by
  obtain ⟨θ,hθ⟩ := gate_exists (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1)
  have hb (t : ℝ) : |θ t*t| ≤ 1 := by
    rcases le_total 1 |t| with hl|hl
    · simp [hθ.out _ hl]
    rw [abs_mul,abs_of_nonneg (hθ.lo _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hθ.hi _)).trans hl
  refine ⟨fun t => B₁ (θ t*t),?_,fun t y hy => ?_⟩
  · filter_upwards [closedBall_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/2)]
      with t ht
    rw [mem_closedBall,Real.dist_eq,sub_zero] at ht
    rw [hθ.on _ ht,one_mul]
  exact (h _ (hb t) _ hy).comp (f := fun z : ℝ × E N => (θ z.1*z.1,z.2))
    (t,y) (((hθ.reg.contDiffAt.comp (f := Prod.fst) _ contDiffAt_fst).mul
      contDiffAt_fst).prodMk contDiffAt_snd)

lemma PathSmooth.closed (hd : Geometry d) (h : PathSmooth d.closed B₁) :
    FieldVariation d d.closed B₁ (speed B₁) := by
  obtain ⟨B,hb,hs⟩ := h.extend
  exact change_time hb (closed_variation hd hs)

lemma PathSmooth.surface (hd : Geometry d) (h : PathSmooth d.surface B₁) :
    FieldVariation d d.surface B₁ (speed B₁) := by
  obtain ⟨B,hb,hs⟩ := h.extend
  exact change_time hb (PulseTrace.Joint.variation hs hd)

end Corner.Plumb
