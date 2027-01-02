module
public import Resonant.PulseFlat.Pool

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

def Vanish (J : Set (ℝ × E N)) (f : Batch ι N) :=
  ∀ e t h x, (h,x) ∈ J → f e t h x = 0

lemma Vanish.germ (hf : Vanish J f) (ho : IsOpen J) (hx : (h,x) ∈ J) (e : ι) (t : ℝ) :
    view f e =ᶠ[𝓝 ((t,h),x)] fun _ => 0 := by
  have hc : ContinuousAt (fun z : Point N => (z.1.2,z.2)) ((t,h),x) :=
    continuousAt_fst.snd.prodMk continuousAt_snd
  exact (hc.eventually (ho.eventually_mem hx)).mono fun z hz => hf _ _ _ _ hz

lemma Vanish.lap (hf : Vanish J f) (ho : IsOpen J) : Vanish J (lap f) := by
  intro e t h x hx
  have hc : ContinuousAt (fun z : E N => (h,z)) x :=
    continuousAt_const.prodMk continuousAt_id
  have he : f e t h =ᶠ[𝓝 x] fun _ => 0 :=
    (hc.eventually (ho.eventually_mem hx)).mono fun z hz => hf _ _ _ _ hz
  have hh := InnerProductSpace.laplacian_congr_nhds he
  rw [InnerProductSpace.laplacian_const] at hh
  exact hh.eq_of_nhds

lemma Vanish.add (hf : Vanish J f) (hg : Vanish J g) : Vanish J (f+g) := by
  intro e t h x hx
  simp only [Pi.add_apply,hf e t _ _ hx,hg e t _ _ hx,add_zero]

lemma Vanish.sub (hf : Vanish J f) (hg : Vanish J g) : Vanish J (f-g) := by
  intro e t h x hx
  simp only [Pi.sub_apply,hf e t _ _ hx,hg e t _ _ hx,sub_zero]

lemma Vanish.mul (hf : Vanish J f) (g : Batch ι N) : Vanish J (g*f) := by
  intro e t h x hx
  simp only [Pi.mul_apply,hf e t _ _ hx,mul_zero]

def core (T : Collar d) := {z : ℝ × E N |
  0 < z.1 ∧ z.2 ∈ region T ∧ |T.ρ z.2| < 2 * Real.sqrt z.1}

def gap (T : Collar d) (K : Set (E N)) :=
  ((univ : Set ℝ) ×ˢ Kᶜ) ∪ core T

lemma core_open (T : Collar d) : IsOpen (core T) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨h,x⟩ ⟨hh,hx,he⟩
  have hs : ContinuousAt (fun z : ℝ × E N => T.ρ z.2) (h,x) :=
    (coord_smooth T x hx).continuousAt.comp continuousAt_snd
  have ht : ContinuousAt (fun z : ℝ × E N => 2 * Real.sqrt z.1) (h,x) :=
    continuousAt_const.mul continuousAt_fst.sqrt
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hh),
    continuousAt_snd.eventually ((region_open T).eventually_mem hx),
    hs.abs.eventually_lt ht he] with z h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

lemma gap_open (hz : Zone T K) : IsOpen (gap T K) :=
  (isOpen_univ.prod hz.compact.isClosed.isOpen_compl).union (core_open T)

lemma core_on (hχ : Gate χ 2 3) (hx : (h,x) ∈ core T) : mask T χ h x = 1 := by
  apply hχ.on
  change |T.ρ x / h^((1:ℝ)/2)| ≤ 2
  rw [abs_div,← Real.sqrt_eq_rpow,abs_of_pos (Real.sqrt_pos.2 hx.1)]
  exact (div_le_iff₀ (Real.sqrt_pos.2 hx.1)).mpr hx.2.2.le

lemma small_core (hh : 0 < h) (hx : x ∈ region T) (he : |T.ρ x| ≤ Real.sqrt h) :
    (h,x) ∈ core T := ⟨hh,hx,he.trans_lt (by linarith [Real.sqrt_pos.2 hh])⟩


end Corner.PulseIter
