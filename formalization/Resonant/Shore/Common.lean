module
public import Resonant.Shore.Uniform

@[expose] public noncomputable section
namespace Corner.Shore
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten RefBuild Mobile Coast
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ} {S : Set (Data N)}
  {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}
open Outside
variable {T : Collar d} {L : ∀ i, Collar (B i)} {u : ℕ → ℝ}


/-- A single choice of gates for the moving family and all the mean paths. -/
structure Plan where
  r : ℝ
  pos : 0 < r
  η : Line
  gate : Gate η r (2*r)
  θ : Line
  switch : Gate θ (2*r) (3*r)
  χ : Line
  χb : Line
  cut : Cut χ r
  wallCut : Cut χb r

structure Fits (P : Plan) (d : Data N) : Prop where
  small : 8*P.r < d.r₀
  wall : Wall d (8*P.r)
  gap : ∀ x, d.r₀ + 8*P.r ≤ surfDist d x + bdryDist d x

lemma plan (hs : SmoothCompactData S) : ∃ P : Plan, ∀ d ∈ S, Fits P d := by
  obtain ⟨a,ha,hw⟩ := wall hs
  obtain ⟨b,hb,hg⟩ := separation hs
  obtain ⟨c,hc,hr⟩ := hs.2.1
  let r := min (min a b) c / 16
  have h : 0 < r := by unfold r; positivity
  have he : 8*r < min (min a b) c := by
    have hh : 0 < min (min a b) c := by positivity
    unfold r
    linarith
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (lt_min_iff.mp he).imp_left lt_min_iff.mp
  obtain ⟨η,hη⟩ := gate_exists h (show r < 2*r by linarith)
  obtain ⟨θ,hθ⟩ := gate_exists (show 0 < 2*r by linarith) (show 2*r < 3*r by linarith)
  obtain ⟨χ,hχ⟩ := cut_exists h
  refine ⟨⟨r,h,η,hη,θ,hθ,χ,χ,hχ,hχ⟩,fun d hd =>
    ⟨h₃.trans_le (hr d hd).1,⟨?_,?_⟩,fun x => (add_le_add_right h₂.le _).trans (hg d hd x)⟩⟩
  · exact mul_pos (by norm_num) h
  exact fun y hy s hs => (hw d hd).local_data y hy s (hs.trans h₁)

variable {P : Plan}

lemma Fits.mean (h : Fits P d) (p : Field N) : Fits P (d.mean p) :=
  ⟨h.small,⟨h.wall.pos,h.wall.local_data⟩,h.gap⟩

lemma Fits.bdry (h : Fits P d) (hd : Geometry d) : BoundaryCollar d P.r :=
  boundary h.wall hd P.pos (by linarith [P.pos]) fun x => by linarith [h.gap x,P.pos]

lemma Fits.split (h : Fits P d) (hx : surfDist d x ≤ d.r₀) : 2*P.r < bdryDist d x := by
  linarith [h.gap x,P.pos]

lemma Fits.separate (h : Fits P d) (hx : bdryDist d x ≤ 2*P.r) : d.r₀ < surfDist d x :=
  lt_of_not_ge fun he => hx.not_gt (h.split he)

def rebase (T : Collar d) (p : Field N) : Collar (d.mean p) :=
  ⟨T.R,T.radius,T.ρ,T.π,T.local_info,T.inverse⟩

/-- Select the coordinates with mean zero, so changing the mean
leaves even their ambient representatives unchanged. -/
def canonical (hd : Geometry d) : Collar d :=
  rebase (Classical.choice (collar (Means.mean_geometry hd
    (show Smooth d.closed (0 : Field N) from fun _ _ => contDiffAt_const)))) d.p

lemma canonical_mean (hd : Geometry d) (hp : Smooth d.closed p) :
    canonical (Means.mean_geometry hd hp) = rebase (canonical hd) p := rfl


end Corner.Shore
