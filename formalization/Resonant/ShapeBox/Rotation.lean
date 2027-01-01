module
public import Resonant.ShapeBox.Cycle

@[expose] public noncomputable section
namespace Corner.ShapeBox
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull Strip
open ShapeStrip ShapeCut ShapeKinetic ShapeSlide
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι : Type} {R : Regime ι} {p : ι → Plane} {d : ι → ℝ}
  {S : Scale} {i j : Axis} {m n k : ℕ} {ρ h t z x C : ℝ} {q : Plane}
  {v : Normal} {P : Revolution} {B : Block v P} {U : ShapeODE.Profile}
  {F : ι → ShapeCut.Box → ℝ}

lemma fields (hd : ∀ᶠ l in R.l, d l ∈ interior B.K) (hs : S.L.potential = v.lower) :
    OperatorJets.Fields B S R (fun _ => (0:Hub)) (shift d R) (fun _ => Prod.snd) := by
  intro i j p n
  let G (l : ι) (s : ℝ × Plane) :=
    s.1 ∈ Icc (0:ℝ) 1 ∧ InBand (R.h l) s.2 ∧ s.2.2 ∈ Icc 0 period ∧
      ∀ᶠ y in 𝓝 (0:Hub), field B S d R i j p l y =
        s.1 * OperatorJets.shifted B S i j (shift d R l) Prod.snd y s.2
  have he : ∀ᶠ l in R.l, ∃ s, G l s := by
    filter_upwards [R.down.eventually B.open_at,hd,R.pos] with l ho hl hp
    obtain ⟨c,hc,q,hq,hx,he⟩ := reduce (R := R) (d := d) (l₀ := l) (ho _ hl) hp S i j (p l)
    exact ⟨(c,q),hc,hq,hx,he⟩
  let a (l : ι) := if h : ∃ s, G l s then h.choose else 0
  have ha : ∀ᶠ l in R.l, G l (a l) := he.mono fun l hl => by
    rw [show a l = hl.choose from dite_eq_left hl]
    exact hl.choose_spec
  have hp : Sample B R d (fun l => (a l).2) :=
    ⟨hd,ha.mono fun _ h => h.2.1,ha.mono fun _ h => h.2.2.1⟩
  have hc : Cost R false (fun l => (a l).1) := by
    apply Cost.of_le (Rate.const R zero_le_one)
    filter_upwards [ha] with l hl
    rw [Real.norm_of_nonneg hl.1.1]
    exact hl.1.2
  exact ((Run.fixed hc).mul (sample hp hs i j n)).congr (ha.mono fun _ h => h.2.2.2)

def moved (B : Block v P) (S : Scale) (d : ι → ℝ) (R : Regime ι) (M : ι → ℕ) (l : ι) :=
  OperatorJets.moved B S (M l) (shift d R l) Prod.snd

theorem rotation (hd : ∀ᶠ l in R.l, d l ∈ interior B.K) (hs : S.L.potential = v.lower)
    {M : ι → ℕ} (hm : Cost R false (fun l => (M l:ℝ))) (n : ℕ) :
    Path R (fun _ => (0:Hub)) false n (moved B S d R M) :=
  OperatorJets.moved_path (data hd) (fields hd hs) hm n

lemma regular (hd : ∀ᶠ l in R.l, d l ∈ interior B.K) (S : Scale) (M : ι → ℕ) :
    ∀ᶠ l in R.l, ContourJets.Regular (moved B S d R M l) 0 :=
  (data hd).reg.mono fun l h => OperatorJets.moved_regular h.1 h.2.1 h.2.2 S (M l)

lemma moved_zero {M : ι → ℕ} {l : ι} (ht : Strip.Valid (B.Y (d l)) (R.h l)) (S : Scale) :
    moved B S d R M l 0 = B.op S (M l) (d l,R.h l) := by
  rw [moved,OperatorJets.moved,shift_zero]
  exact (PairOrbit.matches_op ht S (M l) 0).zero

end Corner.ShapeBox
