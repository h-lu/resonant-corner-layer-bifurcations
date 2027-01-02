module
public import Resonant.Sample.Band

@[expose] public noncomputable section
namespace Corner.Whorl
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore NormalODE Sample
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k l : ℕ} {m n : ℤ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {P : Pool N} {a b : Site N} {c : Sample.Path N} {z : ℝ × E N}
    {F : Slow N X} {G : Slow N Y} {A B : Slow N ℝ}
    {O : Set X} {U : Set Y} {W H : Profile N} {v : Normal}


/-- Slow parameters of the normal equation. The condition at paired data
uses only the two jets specified in the frozen locality clause. -/
structure Amplitude (P : Pool N) (F : Slow N X) : Prop where
  joint : ∀ c : Sample.Path N, ∀ z : ℝ × E N, z.2 ∈ region c.base.tube →
    ContDiffAt ℝ ∞ (along F c) z
  bound : ∀ {ι : Type} {b : ι → Spot P}, (∀ i, (b i).x ∈ band (b i).c.base.d) → Seen b F
  agree : ∀ {a b : Site N} {y}, Twin a.d b.d y → Identical y (F a) (F b)

namespace Amplitude

lemma smooth (h : Amplitude P F) (a : Site N) (x) (hx : x ∈ region a.tube) :
    ContDiffAt ℝ ∞ (F a) x := by
  have hs := space_at (h.joint (still a) (0,x) hx)
  rw [still_run] at hs
  exact hs

lemma pair (h : Amplitude P F) (h' : Amplitude P G) :
    Amplitude P (fun a x => (F a x,G a x)) :=
  ⟨fun c z hz => (h.joint c z hz).prodMk (h'.joint c z hz),
    fun hb => (h.bound hb).pair (h'.bound hb),fun he => (h.agree he).pair (h'.agree he)⟩

lemma post [FiniteDimensional ℝ X] (h : Amplitude P F) {f : X → Y} (hf : ContDiff ℝ ∞ f) :
    Amplitude P (fun a => f ∘ F a) :=
  ⟨fun c z hz => hf.contDiffAt.comp _ (h.joint c z hz),
    fun hb => (h.bound hb).post hf,fun he => (h.agree he).post hf.contDiffAt⟩

lemma diff [FiniteDimensional ℝ X] (h : Amplitude P F) : Amplitude P (spatial F) :=
  ⟨fun c z hz => spatial_reg (h.joint c z hz),
    fun hb => (h.bound hb).diff,fun he => (h.agree he).diff⟩

lemma dir [FiniteDimensional ℝ X] (h : Amplitude P F) (u : E N) :
    Amplitude P (fun a x => fderiv ℝ (F a) x u) :=
  h.diff.post (ContinuousLinearMap.apply ℝ X u).contDiff

lemma mul (h : Amplitude P A) (h' : Amplitude P B) : Amplitude P (A*B) :=
  (h.pair h').post (f := fun z : ℝ × ℝ => z.1*z.2) (contDiff_fst.mul contDiff_snd)

lemma const (P : Pool N) (y : X) : Amplitude P (fun _ _ => y) :=
  ⟨fun _ _ _ => contDiffAt_const, fun _ => Tame.const y _,fun _ => .refl contDiffAt_const⟩

end Amplitude

lemma amplitude_lap (P : Pool N) : Amplitude P lapMean :=
  ⟨fun c _ hz => lap_reg (subset_closure (c.base.tube.local_info _ hz).1),
    fun _ => lap_seen _,fun he => he.lap⟩

lemma amplitude_signed (P : Pool N) : Amplitude P signed :=
  ⟨fun _ z hz => (coord_smooth _ _ hz).comp (f := Prod.snd) z contDiffAt_snd,
    fun h => signed_seen h,fun he => he.signed _ _⟩

lemma amplitude_scale (P : Pool N) : Amplitude P scale :=
  ⟨fun c z hz => ((scale_pos c.base.valid _).1 _ hz).comp (f := Prod.snd) z contDiffAt_snd,
    fun h => scale_seen h,fun he => he.scale _ _⟩


end Corner.Whorl
