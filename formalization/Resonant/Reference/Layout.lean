module
public import Resonant.Reference.Amplitude

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {V U Y Z : Line} {s t a b c : ℝ} {i j k : ℕ}

open Outside Physical NormalODE
variable {z n' : E N}
/-- Fixed radii leave a compact overlap and keep it clear of the boundary collar. -/
structure Layout (d : Data N) where
  T : Collar d
  a : ℝ
  b : ℝ
  c : ℝ
  wall : Wall d a
  η : Line
  χb : Line
  eta : Gate η b c
  short : c < a
  cut : Cut χb b
  lo : ℝ
  hi : ℝ
  small : d.r₀ < lo
  gap : lo < hi
  sep : hi + c < T.R
  θ : Line
  smooth : ContDiff ℝ ∞ θ
  inner : ∀ r, |r| ≤ lo → θ =ᶠ[𝓝 r] fun _ => 1
  outer : ∀ r, hi ≤ |r| → θ =ᶠ[𝓝 r] 0

lemma layout_exists (hd : Geometry d) : Nonempty (Layout d) := by
  obtain ⟨T⟩ := collar hd
  obtain ⟨a,hw⟩ := wall_exists hd
  obtain ⟨u,hu,hu'⟩ := exists_between T.radius
  obtain ⟨j,hj,hj'⟩ := exists_between hu
  obtain ⟨k,hk,hk'⟩ := exists_between hu'
  obtain ⟨θ,hθ⟩ := gate_exists (hd.tube.1.trans hu) hk
  obtain ⟨r,hr,hr'⟩ := exists_between hk'
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min hw.pos (sub_pos.mpr hr'))
  obtain ⟨b,hb,hb'⟩ := exists_between hc
  obtain ⟨η,he⟩ := gate_exists hb hb'
  obtain ⟨χb,hd'⟩ := cut_exists hb
  refine ⟨T,a,b,c,hw,η,χb,he,(lt_min_iff.mp hc').1,hd',j,r,hj,hj'.trans (hk.trans hr),
    by linarith [(lt_min_iff.mp hc').2],θ,hθ.reg,?_,?_⟩
  · intro s hs
    exact (continuous_abs.continuousAt.eventually (gt_mem_nhds (hs.trans_lt hj'))).mono
      fun _ ht => hθ.on _ (le_of_lt ht)
  intro s hs
  exact (continuous_abs.continuousAt.eventually (lt_mem_nhds (hr.trans_le hs))).mono
    fun _ ht => hθ.out _ (le_of_lt ht)

def rim (d : Data N) (b : ℝ) := {x ∈ d.closed | bdryDist d x ≤ b}
def surfDist (d : Data N) (x : E N) := infDist x d.surface

lemma compact_rim (hd : Geometry d) (b : ℝ) : IsCompact (rim d b) :=
  hd.compact.inter_right (isClosed_le (continuous_infDist_pt _) continuous_const)

lemma surfDist_cont (d : Data N) : Continuous (surfDist d) := continuous_infDist_pt _

lemma past_off (hx : x ∈ d.closed) (ht : 0 < surfDist d x) : x ∈ off d :=
  ⟨hx,fun hz => ht.ne (infDist_zero_of_mem (s := d.surface) ⟨hx,hz⟩).symm⟩

namespace Layout
variable (P : Layout d)

lemma pos (hd : Geometry d) : 0 < P.lo := hd.tube.1.trans P.small
lemma bc : P.b < P.c := P.eta.tight
lemma ba : P.b < P.a := P.bc.trans P.short
lemma high : P.hi < P.T.R := by linarith [P.sep,P.bc,P.cut.1]

lemma split (hd : Geometry d) (hx : surfDist d x ≤ P.hi) : P.c < bdryDist d x := by
  unfold surfDist at hx
  linarith [P.sep,separation hd P.T x]

lemma rim_far (hd : Geometry d) (hx : x ∈ rim d P.b) : P.hi < surfDist d x :=
  lt_of_not_ge fun h => (P.split hd h).not_ge (hx.2.trans P.bc.le)

lemma rim_off (hd : Geometry d) : rim d P.b ⊆ off d := fun _ hx =>
  past_off hx.1 (((P.pos hd).trans P.gap).trans (P.rim_far hd hx))

lemma bdry (hd : Geometry d) : BoundaryCollar d P.b :=
  P.wall.boundary hd P.T P.cut.1 P.ba.le (by linarith [P.small,P.gap,P.bc,P.sep])

lemma ray_in (hd : Geometry d) (hz : z ∈ frontier d.Ω) (hn : Outward d.Ω z n')
    (hs : s ∈ Ico 0 P.b) : z-s • n' ∈ rim d P.b := by
  have h := (P.bdry hd).2 _ hz _ hn _ hs
  exact ⟨h.1,h.2.2.1.trans_le hs.2.le⟩

lemma ray_segment (hd : Geometry d) (hz : z ∈ frontier d.Ω) (hn : Outward d.Ω z n')
    (hs : s ∈ Ico 0 P.b) : segment ℝ z (z-s • n') ⊆ rim d P.b := by
  rintro _ ⟨a,b,ha,hb,he,rfl⟩
  rw [smul_sub,← add_sub_assoc,← add_smul,he,one_smul,smul_smul]
  exact P.ray_in hd hz hn ⟨mul_nonneg hb hs.1,
    (mul_le_of_le_one_left hs.1 (by linarith : b ≤ 1)).trans_lt hs.2⟩

lemma phase_ok (hd : Geometry d) :
    Phase d (rate d) (phase d P.η) (defect d P.η) :=
  P.wall.make_phase hd P.eta P.cut.1 P.short

def Out (W : Coeff N) := Outer (off d) (rate d) (phase d P.η)
  (defect d P.η) d.m (amplitude d P.η P.χb) W
def ext (W : Coeff N) := outside d.m (rate d) (phase d P.η) W

lemma exists_out (hd : Geometry d) :
    ∃ W, P.Out W ∧ ∀ l : ℕ, ∀ h > 0, Neumann d (P.ext W l h) :=
  P.wall.outer hd P.eta P.short P.cut

end Layout

end Corner.RefBuild
