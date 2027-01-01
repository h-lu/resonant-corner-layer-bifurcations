module
public import Resonant.ShapeAmp.Calculus
public import Resonant.Compass.Null

@[expose] public noncomputable section
namespace Corner.ShapeAmp
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open ShapeODE (Profile Sector Growing Plane)
open ShapePulse (Light)
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ k : ℝ} {l m n j i : ℕ} {p q : Plane}
  {F G U V : Profile} {X Y : ℝ → Line} {m₀ m₁ : ℤ}
  {A B D W T : Plane → Wave} {d e : Plane → ℂ} {α β : ℂ} {f g w u : Wave}

lemma bracket_field (F G : Profile) (p : Plane) :
    bracket (field F p) (field G p) = (avg (ShapePulse.moments F G p.1):ℂ) := by
  simp only [bracket,field,Envelope.toWave,cylInt,← starRingEnd_apply,Complex.conj_ofReal,
    ← Complex.ofReal_mul,integral_complex_ofReal,intervalIntegral.integral_ofReal,
    avg,ShapePulse.moments,Envelope.moment,Complex.ofReal_div]

lemma Amp.pair_base (ha : Amp I A) (hf : Light I F) (ho : IsOpen I) :
    Scalar I (fun p => bracket (field F p) (A p)) := by
  have ht := Amp.wave hf
  induction ha with
  | wave h =>
    simp only [bracket_field]
    exact Scalar.avg ho (hf.toPulse.moments h.toPulse ho)
  | add a b i j =>
    exact (i.add j).congr ho fun _ hp =>
      Quartic.bracket_add (ht.rapid hp) (a.rapid hp) (b.rapid hp)
  | scale h a i =>
    exact (h.mul i).congr ho fun _ hp => Quartic.bracket_mul (ht.rapid hp) (a.rapid hp) _
  | congr _ he i =>
    exact i.congr ho fun _ hp => congrArg (bracket _) (he hp)

lemma Amp.pair (ha : Amp I A) (hb : Amp I B) (ho : IsOpen I) :
    Scalar I (fun p => bracket (A p) (B p)) := by
  induction ha with
  | wave h => exact hb.pair_base h ho
  | add a b i j =>
    exact (i.add j).congr ho fun _ hp =>
      Compass.left_add (a.rapid hp) (b.rapid hp) (hb.rapid hp)
  | scale h a i =>
    exact (h.star.mul i).congr ho fun _ hp => Compass.left_mul (a.rapid hp) (hb.rapid hp) _
  | congr _ he i =>
    exact i.congr ho fun _ hp => congrArg (fun f => bracket f _) (he hp)

abbrev Terms := ℕ → Plane → Wave
abbrev Energy := ℕ → Plane → ℂ
abbrev Action := Plane → Wave → Wave
abbrev Powers := ℕ → Action

def cross (A : Terms) (n : ℕ) : Plane → ℂ :=
  ∑ i ∈ Finset.range n, fun p => bracket (A (i+1) p) (A (n-i) p)

def target (A : Terms) (n : ℕ) (p : Plane) : ℂ := -((cross A n p).re:ℂ)/2

lemma regular_target {A : Terms} (ha : ∀ n, Amp I (A n)) (ho : IsOpen I) (n : ℕ) :
    Scalar I (target A n) := by
  have hs : Scalar I (cross A n) := Scalar.sum _ fun _ _ => (ha _).pair (ha _) ho
  exact fun _ hp => (hs.real.neg _ hp).div_const _

end Corner.ShapeAmp
