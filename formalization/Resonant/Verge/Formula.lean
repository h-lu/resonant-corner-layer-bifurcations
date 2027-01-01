module
public import Resonant.Verge.Rate

@[expose] public noncomputable section
namespace Corner.Verge
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
open Gauge Lens OuterPath Weave FirstTrace Plumb Physical
variable {q : ι → ℝ} {U : ι → X → ℝ} {B : ι → X → ℝ} {V : ι → Y → ℝ}
variable {N : ℕ} {M : Setup N} {b : ι → Probe M} {L A : ℝ}
    {p : Probe M} {u : Piece N} {v : Normal} {P : Product M v}
    {d : Data N} {y : E N} {s r t h : ℝ} {c : Sample.Path N} {R : Set (E N)}
variable {z n₀ : E N} {D₀ : Set (E N)}


variable {a₀ : Site N}

lemma amplitude_value (ha : Fits M.cut a₀.d) (hz : z ∈ frontier a₀.d.Ω)
    (hn : Outward a₀.d.Ω z n₀) (hs : s ∈ Set.Ico 0 M.r) :
    edge M a₀ (z-s • n₀) = -M.χb s * (fderiv ℝ a₀.d.m z n₀ / rate a₀.d z) := by
  let d := a₀.d
  have hd := a₀.valid
  let x := z-s • n₀
  have he : x = ray d z s := by unfold x; rw [ray,inward_eq hd hz hn,smul_neg,sub_eq_add_neg]
  have ht : |s| < M.r := (abs_of_nonneg hs.1).trans_lt hs.2
  have hu : coords d x = (z,s) := he ▸
    (ha.wall.local_data _ hz s (ht.trans (M.cut.gate.tight.trans M.gap))).1
  have hr : depth d x = s := congrArg Prod.snd hu
  have hp := (rate_pos hd).2 _ (wall_off hd hz)
  have hf : flux (rate d) (phase d M.η) d.m z = fderiv ℝ d.m z n₀ / rate d z := by
    rw [flux,ha.wall.phase_gradient hd M.cut.gate M.pos hz hn,map_smul,smul_eq_mul]
    unfold d
    field_simp
  change amplitude d M.η M.χb x = _
  rw [RefBuild.amplitude,hr,show foot d x = z from congrArg Prod.fst hu,hf]

lemma leading_eq (ha : Fits M.cut a₀.d) (hz : z ∈ frontier a₀.d.Ω)
    (hn : Outward a₀.d.Ω z n₀) (hs : s ∈ Set.Ico 0 M.r) (D : Set (E N)) :
    (fun h => firstWall M a₀ D h (z-s • n₀)) =
      eMode (rate a₀.d (z-s • n₀)*s) (edge M a₀ (z-s • n₀)) (pulse 1 0) := by
  funext h
  rw [amplitude_value ha hz hn hs,firstWall,edge,distance,
    ha.wall.lead_term a₀.valid M.cut.gate M.gap M.cut.wallCut hz hn hs]
  simp [eMode,pulse,mul_assoc]

lemma boundary_eq (ha : Fits M.cut a₀.d) (hz : z ∈ frontier a₀.d.Ω)
    (hn : Outward a₀.d.Ω z n₀) (hs : s ∈ Set.Ico 0 M.r) :
    (fun h => boundaryTerm a₀.d M.χb h z n₀ s) =
      eMode (rate a₀.d z*s) (edge M a₀ (z-s • n₀)) (pulse 1 0) := by
  funext h
  rw [amplitude_value ha hz hn hs]
  simp [boundaryTerm,eMode,eps,expo,pulse,rate,neg_div,mul_assoc]

def rateDifference (U : Line) (a b s h : ℝ) :=
  eps h * (U (a*s/eps h) - U (b*s/eps h))

lemma rate_bound (M : Setup N) {V : Line} (hV : Modes V) :
    ∃ C > 0, ∀ d ∈ M.P.S, ∀ z ∈ frontier d.Ω, ∀ n, Outward d.Ω z n →
      ∀ s ∈ Set.Ico 0 M.r, ∀ h > 0,
      |rateDifference V (rate d (z-s • n)) (rate d z) s h| ≤ C*h^3 := by
  obtain ⟨m,hm,hlo⟩ := M.lower_rate
  obtain ⟨D,hD,hli⟩ := rate_lip M
  obtain ⟨C,hC,hb⟩ := hV.rate_error hm hD
  refine ⟨C,hC,fun d hd z hz n hn s hs h hh => ?_⟩
  have hm₁ := hlo _ hd _ (edge_far M hd ((M.fits d hd).ray_in (M.P.compact.1 _ hd) hz hn hs))
  have hm₂ := hlo _ hd _ (M.wall_distant hd hz)
  have hu := hb _ _ _ _ hm₁ hm₂ hs.1 (eps_pos hh) (hli _ hd _ hz _ hn _ hs)
  rw [rateDifference,abs_mul,abs_of_pos (eps_pos hh),eps_sq hh]
  exact (mul_le_mul_of_nonneg_left hu (eps_pos hh).le).trans_eq (by ring)

end Corner.Verge
