module
public import Resonant.PulseIter.Forcing

@[expose] public noncomputable section
namespace Corner.PulseIter
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : PulseBatch.Letter N} {e : ι}
open Outside Physical
variable {d : Data N} {T : Collar d} {P Q : ι → Field N} {D : Set (E N)}
  {m : ℕ} {U V : Family N} {χ : Line}
open PulseFlat Annulus
variable {p₀ : Pulses N} {γ : ℝ} {Y : Set (Field N)} {u₀ u₁ : Controls}
variable {J : Set (ℝ × E N)} {L : Layout d} {W : Coeff N} {ν : Normal} {η : Line}
open PulseIter
variable {G F : Batch ι N}

structure Scheme (T : Collar d) (K : Set (E N)) (U : Family N) (χ : Line) : Prop where
  geom : Geometry d
  zone : Zone T K
  gate : Gate χ 2 3
  small : Slow K T.ρ 1 (defect d U)

lemma scheme (hd : Geometry d) (hz : Zone L.T K) (hχ : Gate χ 2 3)
    (hu : PulseBase.Prepared ν d D L W η U) : Scheme L.T K U χ :=
  ⟨hd,hz,hχ,hz.defect hd hu.tube hu.pre⟩

def cubeH (N : ℕ) : Family N := fun h _ => h^3

def update (d : Data N) (U : Family N) (G f : Batch ι N) :=
  PulseBatch.lift (denom d)⁻¹ *
    (PulseBatch.lift (cubeH N) * (G + lap f) - PulseBatch.lift (defect d U) * f - f*f)

def approx (d : Data N) (U : Family N) (G : Batch ι N) : ℕ → Batch ι N
  | 0 => 0
  | n+1 => update d U G (approx d U G n)

lemma cube_bound (K : Set (E N)) (ρ : Field N) : Slow K ρ 3 (cubeH N) := by
  apply of_est
  have h := pow_est K 0 3
  norm_num at h
  exact h

lemma lap_difference (hf : Ready K f) (hg : Ready K g) :
    LocalEq K (lap (f-g)) (lap f - lap g) := by
  filter_upwards [hf,hg] with h hf hg e t x hx
  filter_upwards [((hf e t _ hx).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).eventually (by simp),
    ((hg e t _ hx).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).eventually (by simp)]
    with ⟨⟨s,r⟩,y⟩ h₁ h₂
  have hF : ContDiffAt ℝ 2 (f e s r) y := h₁.comp (f := fun z => ((s,r),z)) y
    (contDiffAt_const.prodMk contDiffAt_id)
  have hG : ContDiffAt ℝ 2 (g e s r) y := h₂.comp (f := fun z => ((s,r),z)) y
    (contDiffAt_const.prodMk contDiffAt_id)
  exact hF.laplacian_sub hG

lemma Scheme.step (hs : Scheme T K U χ) (hG : Fast K T.ρ 0 G)
    (hf : Fast K T.ρ 3 f) : Fast K T.ρ 3 (update d U G f) := by
  have h₁ := (hG.add (hf.lap.lower (by norm_num))).by_coeff (cube_bound _ _)
    (c := 3) (by norm_num)
  have h₂ := hf.by_coeff hs.small (c := 3) (by norm_num)
  exact ((h₁.sub h₂).sub ((hf.mul hf).lower (by norm_num))).by_coeff
    (hs.zone.denom_slow hs.geom) (by norm_num)

lemma Scheme.control (hs : Scheme T K U χ) (hG : Fast K T.ρ 0 G) (n : ℕ) :
    Fast K T.ρ 3 (approx d U G n) := by
  induction n with
  | zero => exact zero_fast _ _ _
  | succ _ ih => exact hs.step hG ih

lemma Scheme.gain (hs : Scheme T K U χ) (G : Batch ι N) (hf : Fast K T.ρ 3 f)
    (hg : Fast K T.ρ 3 g) (hi : Fast K T.ρ a (f-g)) :
    Fast K T.ρ (a+1) (update d U G f - update d U G g) := by
  have h₁ := (hi.lap.congr (lap_difference hf.ready hg.ready)).by_coeff
    (cube_bound _ _) (c := a+1) (by linarith)
  have h₂ := hi.by_coeff hs.small (c := a+1) (by linarith)
  have h₃ := ((hf.add hg).mul hi).lower (b := a+1) (by linarith)
  have he := ((h₁.sub h₂).sub h₃).by_coeff (hs.zone.denom_slow hs.geom)
    (c := a+1) (by simp)
  convert he using 1
  unfold update
  ring

lemma Scheme.increments (hs : Scheme T K U χ) (hG : Fast K T.ρ 0 G) (n : ℕ) :
    Fast K T.ρ ((n:ℝ)+3) (approx d U G (n+1) - approx d U G n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_add,show approx d U G 0 = 0 from rfl,sub_zero]
    exact hs.control hG 1
  | succ n ih =>
    rw [show ((n+1 : ℕ):ℝ)+3 = ((n:ℝ)+3)+1 by push_cast; ring]
    exact hs.gain _ (hs.control hG _) (hs.control hG _) ih

lemma approx_off (hG : Vanish J G) (ho : IsOpen J) (d : Data N) (U : Family N) (n : ℕ) :
    Vanish J (approx d U G n) := by
  induction n with
  | zero => exact fun _ _ _ _ _ => rfl
  | succ _ ih =>
    exact ((((hG.add (ih.lap ho)).mul _).sub (ih.mul _)).sub (ih.mul _)).mul _


end Corner.PulseIter
