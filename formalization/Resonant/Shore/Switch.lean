module
public import Resonant.Shore.Common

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


variable {P : Plan}

lemma Fits.phase_ok (h : Fits P d) (hd : Geometry d) :
    Phase d (rate d) (phase d P.η) (defect d P.η) :=
  h.wall.make_phase hd P.gate P.pos (by linarith [P.pos])

lemma Fits.ray_in (h : Fits P d) (hd : Geometry d)
    (hz : z ∈ frontier d.Ω) (hn : Outward d.Ω z n)
    (hs : s ∈ Ico 0 P.r) : z-s • n ∈ rim d P.r := by
  have a := (h.bdry hd).2 _ hz _ hn _ hs
  exact ⟨a.1,a.2.2.1.trans_le hs.2.le⟩

lemma Fits.ray_segment (h : Fits P d) (hd : Geometry d)
    (hz : z ∈ frontier d.Ω) (hn : Outward d.Ω z n)
    (hs : s ∈ Ico 0 P.r) : segment ℝ z (z-s • n) ⊆ rim d P.r := by
  rintro _ ⟨a,b,ha,hb,he,rfl⟩
  rw [smul_sub,← add_sub_assoc,← add_smul,he,one_smul,smul_smul]
  exact h.ray_in hd hz hn ⟨mul_nonneg hb hs.1,
    (mul_le_of_le_one_left hs.1 (by linarith : b ≤ 1)).trans_lt hs.2⟩

def blend (P : Plan) (T : Collar d) (x : E N) :=
  if x ∈ region T then P.θ (T.ρ x) else 0

lemma blend_eq (P : Plan) (hx : x ∈ region T) :
    blend P T =ᶠ[𝓝 x] P.θ ∘ T.ρ :=
  ((region_open T).eventually_mem hx).mono fun _ hy => ite_eq_left hy

lemma blend_one (h : Fits P d) (T : Collar d) (hx : surfDist d x ≤ P.r) :
    blend P T =ᶠ[𝓝 x] fun _ => 1 := by
  have hs : surfDist d x < 2*P.r := by linarith [P.pos]
  have ht : 2*P.r < T.R := lt_trans (by linarith [P.pos,h.small]) T.radius
  filter_upwards [(surfDist_cont d).continuousAt.eventually (gt_mem_nhds hs)] with y hy
  have hu : surfDist d y < 2*P.r := hy
  rw [blend,ite_eq_left (show y ∈ region T from hu.trans ht)]
  exact P.switch.on _ ((T.local_info _ (hu.trans ht)).2.2.2.2.2.1.trans_le hu.le)

lemma blend_zero (P : Plan) (T : Collar d) (hx : 4*P.r ≤ surfDist d x) :
    blend P T =ᶠ[𝓝 x] 0 := by
  have hs : 3*P.r < surfDist d x := by linarith [P.pos]
  filter_upwards [(surfDist_cont d).continuousAt.eventually (lt_mem_nhds hs)] with y hy
  unfold blend
  split_ifs with hh
  · exact P.switch.out _ ((le_of_lt hy).trans (T.local_info _ hh).2.2.2.2.2.1.ge)
  rfl

lemma blend_reg (h : Fits P d) (T : Collar d) : ContDiff ℝ ∞ (blend P T) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases le_total (4*P.r) (surfDist d x) with hx|hx
  · exact contDiffAt_const.congr_of_eventuallyEq (blend_zero P T hx)
  have hm : x ∈ region T := hx.trans_lt (lt_trans (by linarith [P.pos,h.small]) T.radius)
  exact (P.switch.reg.contDiffAt.comp _ (coord_smooth T x hm)).congr_of_eventuallyEq
    (blend_eq P hm)

lemma far_lower (hd : Geometry d) (hx : x ∈ d.closed \ d.strip) : d.r₀ ≤ surfDist d x := by
  obtain ⟨T⟩ := collar hd
  by_contra! h
  have ht := T.local_info _ (h.trans T.radius)
  exact hx.2 ⟨_,ht.2.2.2.1,_,abs_lt.mp (ht.2.2.2.2.2.1.trans_lt h),ht.2.2.2.2.1⟩


end Corner.Shore
