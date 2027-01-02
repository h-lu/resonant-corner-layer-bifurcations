module
public import Resonant.RadialApprox.Potential
public import Resonant.Velocity.Majorant

@[expose] public noncomputable section
namespace Corner.ScaledLine
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n k : ℕ} {v : Normal} {R : Family N} {a b c s r t h : ℝ}
  {i j : Bool} {f g u w : Line} {U V W : ℝ → Line} {K S : Set ℝ}
open Velocity

structure Envelope (i : Bool) (f : Line) : Prop where
  basic : Major f
  rapid : i = true → Decay.Exponential f

lemma Envelope.add (hf : Envelope i f) (hg : Envelope i g) :
    Envelope i (fun s => f s + g s) :=
  ⟨hf.basic.add hg.basic,fun h => (hf.rapid h).add (hg.rapid h)⟩

lemma Envelope.mul (hf : Envelope i f) (hg : Envelope j g) :
    Envelope (i || j) (fun s => f s * g s) := by
  refine ⟨hf.basic.mul hg.basic,fun h => ?_⟩
  rcases Bool.or_eq_true_iff.mp h with hi|hj
  · exact (hf.rapid hi).grow hg.basic.growth
  exact (hg.rapid hj).swap hf.basic.growth

lemma Envelope.const (ha : 0 ≤ a) : Envelope false (fun _ => a) :=
  ⟨Major.const ha,by simp⟩

lemma Envelope.coord : Envelope false (fun t => |t|) := ⟨Major.coord,by simp⟩

lemma Envelope.abs_poly (hc : Continuous f) (hf : PolynomialGrowth f) :
    Envelope false (fun s => |f s|) := ⟨Major.abs hc hf,by simp⟩

lemma Envelope.abs_exp (hc : Continuous f) (hf : Decay.Exponential f) :
    Envelope true (fun s => |f s|) := by
  obtain ⟨M,hM,hm⟩ := hf.bounded hc
  refine ⟨Major.abs hc (PolynomialGrowth.bounded hM hm),fun _ => ⟨?_,?_⟩⟩
  · intro b hb
    obtain ⟨c,hc,he⟩ := hf.1 b hb
    exact ⟨c,hc,he.mono fun t ht => by simpa using ht⟩
  intro b hb
  obtain ⟨c,hc,he⟩ := hf.2 b hb
  exact ⟨c,hc,he.mono fun t ht => by simpa using ht⟩

lemma Envelope.int (hf : Envelope true f) : Integrable f :=
  (hf.rapid rfl).int hf.basic.cont

/-- A first-order error bound on the scaled band, measured by a polynomial
or a rapidly decreasing majorant according to the first parameter. -/
def Tracks (i : Bool) (K : Set ℝ) (U : ℝ → Line) (f : Line) :=
  Continuous f ∧ ∃ P, Envelope i P ∧ (∀ s, |f s| ≤ P s) ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s, h*s ∈ K → |U h s - f s| ≤ h * P s

lemma Tracks.fixed (hc : Continuous f) (hf : Envelope i (fun s => |f s|)) (K : Set ℝ) :
    Tracks i K (fun _ => f) f := by
  refine ⟨hc,_,hf,fun _ => le_rfl,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh s _
  rw [sub_self,abs_zero]
  exact mul_nonneg (le_of_lt hh) (abs_nonneg _)

lemma Tracks.const (a : ℝ) (K : Set ℝ) : Tracks false K (fun _ _ => a) (fun _ => a) :=
  fixed continuous_const (Envelope.const (abs_nonneg a)) K

lemma Tracks.poly (hc : Continuous f) (hf : PolynomialGrowth f) (K : Set ℝ) :
    Tracks false K (fun _ => f) f := fixed hc (Envelope.abs_poly hc hf) K

lemma Tracks.exp (hc : Continuous f) (hf : Decay.Exponential f) (K : Set ℝ) :
    Tracks true K (fun _ => f) f := fixed hc (Envelope.abs_exp hc hf) K

end Corner.ScaledLine
